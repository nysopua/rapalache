//! What `quint compile` gets wrong, or leaves out, when a module uses another one. This reads the modules as they are
//! before `quint compile` puts them together, from `quint typecheck --out`.

use rapalache::checker::{check, Options};
use rapalache::ir::{self, input, unsupported, Def, Error, Res, Ty, K};
use serde_json::{json, Value as J};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub struct Linked {
    modules: HashMap<String, Vec<J>>,
    /// For each node that is a name: the definition that it means.
    table: J,
    types: J,
    /// For each definition: its module, and its place there.
    places: HashMap<String, (String, usize)>,
}

fn id(j: &J) -> String {
    j["id"].to_string()
}
fn str_of<'a>(j: &'a J, key: &str) -> &'a str {
    j[key].as_str().unwrap_or("")
}

/// A module as one place uses it: each instance has its own values of the constants.
struct Context {
    module: String,
    /// The values of the constants, and the context where they are written. `None` if it is not an instance.
    instance: Option<(J, usize)>,
}

/// The ASSUME cannot be judged.
enum Stop {
    /// It uses a constant of the module of this context, which is not an instance, so that it has no value.
    Open(usize),
    Error(Error),
}
impl From<Error> for Stop {
    fn from(e: Error) -> Self {
        Stop::Error(e)
    }
}
fn stop<T>(why: impl Into<String>) -> Result<T, Stop> {
    Err(Stop::Error(Error::Unsupported(why.into())))
}

impl Linked {
    pub fn new(mut j: J) -> Result<Self, String> {
        let mut modules = HashMap::new();
        let mut places = HashMap::new();
        for m in j["modules"].as_array_mut().ok_or("quint typecheck gave no modules")? {
            let J::Array(ds) = m["declarations"].take() else { return Err("a module without declarations".into()) };
            let name = str_of(m, "name").to_string();
            places.extend(ds.iter().enumerate().map(|(i, d)| (id(d), (name.clone(), i))));
            modules.insert(name, ds);
        }
        Ok(Linked { modules, table: j["table"].take(), types: j["types"].take(), places })
    }

    fn declarations(&self, module: &str) -> &[J] {
        self.modules.get(module).map_or(&[], |ds| ds)
    }

    /// Of the names that `import` or `export` takes from a module, those that are `all`, as they are called afterwards.
    fn renamed(i: &J, all: BTreeSet<String>) -> BTreeSet<String> {
        match i["defName"].as_str() {
            Some("*") => all,
            Some(one) => all.into_iter().filter(|x| x == one).collect(),
            None => {
                let prefix = i["qualifiedName"].as_str().unwrap_or(str_of(i, "protoName"));
                all.into_iter().map(|x| format!("{prefix}::{x}")).collect()
            }
        }
    }

    /// The variables that a module has for those that import it.
    fn exported(&self, module: &str) -> BTreeSet<String> {
        let ds = self.declarations(module);
        let mut all: BTreeSet<String> = ds.iter().filter(|d| d["kind"] == "var").map(|d| str_of(d, "name").into()).collect();
        for d in ds.iter().filter(|d| d["kind"] == "export") {
            all.extend(Self::renamed(d, self.exported(str_of(d, "protoName"))));
        }
        all
    }

    /// The variables that a module can name without an instance.
    fn plain(&self, module: &str) -> BTreeSet<String> {
        let ds = self.declarations(module);
        let mut all: BTreeSet<String> = ds.iter().filter(|d| d["kind"] == "var").map(|d| str_of(d, "name").into()).collect();
        for d in ds.iter().filter(|d| d["kind"] == "import") {
            all.extend(Self::renamed(d, self.exported(str_of(d, "protoName"))));
        }
        all
    }

    /// The instances in a module that have no name of their own, as in `import P(N = 5).*`.
    fn unnamed(&self, module: &str) -> impl Iterator<Item = &str> {
        let ds = self.declarations(module).iter();
        ds.filter(|d| d["kind"] == "instance" && d["qualifiedName"].is_null()).map(|d| str_of(d, "protoName"))
    }

    /// The variables of a module and of all modules that it uses, without what stands before `::` in their names.
    /// It need not be able to name them itself: a definition from another module can have them.
    fn inside<'a>(&'a self, module: &'a str) -> HashSet<&'a str> {
        let (mut all, mut seen, mut todo) = (HashSet::new(), HashSet::new(), vec![module]);
        while let Some(m) = todo.pop() {
            if seen.insert(m) {
                let ds = self.declarations(m);
                all.extend(ds.iter().filter(|d| d["kind"] == "var").map(|d| str_of(d, "name")));
                todo.extend(ds.iter().filter_map(|d| d["protoName"].as_str()));
            }
        }
        all
    }

    /// `quint compile` 0.35.1 mixes up two variables in
    /// ```quint
    /// import Counter.*        // has the variable x
    /// import Proto(N = 5).*   // also imports Counter.*, so that it has an x of its own
    /// ```
    /// Here, x is that of the first line. But it becomes that of the second one.
    pub fn mixed_up(&self, main: &str) -> Res<()> {
        let (mut seen, mut todo) = (HashSet::new(), vec![main]);
        while let Some(m) = todo.pop() {
            if !seen.insert(m) {
                continue;
            }
            let plain = self.plain(m);
            for p in self.unnamed(m) {
                let inside = self.inside(p);
                if let Some(x) = plain.iter().find(|x| inside.contains(x.rsplit("::").next().unwrap())) {
                    return unsupported(format!(
                        "the variable {x} in module {m}. {p} has an {x} of its own, and quint compile mixes up the two. \
                         Give the instance a name, as in `import {p}(...) as p`"
                    ));
                }
            }
            todo.extend(self.declarations(m).iter().filter_map(|d| d["protoName"].as_str()));
        }
        Ok(())
    }

    /// Checks each ASSUME of the modules that `main` uses, which `quint compile` leaves out. Those of `main` itself are
    /// not left out. An error of the kind `Unsupported` means that it is not known whether they hold.
    pub fn assumes(&self, main: &str, opt: &Options) -> Res<()> {
        let mut r = Resolver { linked: self, contexts: vec![], found: HashMap::new(), types: RefCell::default() };
        r.context(main, None);
        let mut next = 0;
        while next < r.contexts.len() {
            let module = r.contexts[next].module.clone();
            for d in self.declarations(&module) {
                match str_of(d, "kind") {
                    "import" => drop(r.context(str_of(d, "protoName"), None)),
                    "export" if !self.uses(&module, str_of(d, "protoName")) => drop(r.context(str_of(d, "protoName"), None)),
                    "instance" => drop(r.context(str_of(d, "protoName"), Some((d, next)))),
                    _ => (),
                }
            }
            next += 1;
        }
        let mut unknown = None;
        for c in 1..r.contexts.len() {
            let module = &r.contexts[c].module;
            for d in self.declarations(module).iter().filter(|d| d["kind"] == "assume") {
                let place = match str_of(d, "name") {
                    "_" => format!("an ASSUME of module {module}"),
                    n => format!("the ASSUME {n} of module {module}"),
                };
                match r.holds(d, c, opt) {
                    Ok(true) => (),
                    Err(Stop::Open(own)) if own == c => (),
                    Ok(false) => return input(format!("{place} is false")),
                    Err(Stop::Error(Error::Input(e))) => return input(format!("{place}: {e}")),
                    Err(e) => {
                        let why = if let Stop::Error(Error::Unsupported(e)) = e { e } else { "a constant without a value".into() };
                        unknown.get_or_insert(format!("{place}, which quint compile leaves out: {why}"));
                    }
                }
            }
        }
        unknown.map_or(Ok(()), unsupported)
    }

    /// Whether a module imports another one, or has an instance of it.
    fn uses(&self, module: &str, other: &str) -> bool {
        self.declarations(module).iter().any(|d| d["protoName"] == other && d["kind"] != "export")
    }
}

/// Collects the definitions that an ASSUME needs, with a name for each that no other one has.
struct Resolver<'a> {
    linked: &'a Linked,
    contexts: Vec<Context>,
    /// The places in `contexts`: for a module, and for an instance by its number and the context that it is in
    found: HashMap<(String, usize), usize>,
    types: RefCell<serde_json::Map<String, J>>,
}

/// The definitions in the order in which they need each other
#[derive(Default)]
struct Needed {
    names: HashSet<String>,
    declarations: Vec<J>,
}

impl Resolver<'_> {
    fn context(&mut self, module: &str, instance: Option<(&J, usize)>) -> usize {
        let key = instance.map_or((module.to_string(), usize::MAX), |(d, parent)| (id(d), parent));
        *self.found.entry(key).or_insert_with(|| {
            let instance = instance.map(|(d, parent)| (d["overrides"].clone(), parent));
            self.contexts.push(Context { module: module.into(), instance });
            self.contexts.len() - 1
        })
    }

    fn holds(&self, assume: &J, c: usize, opt: &Options) -> Result<bool, Stop> {
        let mut needed = Needed::default();
        let e = self.copy(&assume["assumption"], c, &mut needed)?;
        needed.declarations.push(json!({ "kind": "assume", "name": "rapalache!Assume", "assumption": e }));
        let types = std::mem::take(&mut *self.types.borrow_mut());
        let j = json!({
            "main": "assume", "modules": [{ "name": "assume", "declarations": needed.declarations }], "types": types,
        });
        let mut m = rapalache::quint::module(&j)?;
        // A state machine that does nothing.
        m.vars.push("x".into());
        let zero = ir::mk(Ty::Int, K::Int("0".into()));
        let x = ir::op(Ty::Int, "PRIME", vec![ir::name(Ty::Int, "x")]);
        let body = ir::op(Ty::Bool, "EQ", vec![x, zero]);
        m.defs.push(Rc::new(Def { name: "start".into(), params: vec![], body, recursive: false }));
        let opt = Options {
            init: "start".into(),
            next: "start".into(),
            inv: vec![],
            temporal: vec![],
            observe: vec![],
            inductive: None,
            cinit: None,
            length: 0,
            deadlock: false,
            timeout: opt.timeout,
            quiet: true,
        };
        match check(&m, &opt) {
            Ok(rapalache::checker::Outcome::NoError) => Ok(true),
            Ok(_) => stop("Z3 gave up"),
            Err(Error::Input(e)) if e == rapalache::checker::NO_CONSTANTS => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    /// An expression as it is in a context, for a module that has all that it needs.
    fn copy(&self, j: &J, c: usize, needed: &mut Needed) -> Result<J, Stop> {
        let o = match j {
            J::Array(a) => return Ok(J::Array(a.iter().map(|x| self.copy(x, c, needed)).collect::<Result<_, _>>()?)),
            J::Object(o) => o,
            _ => return Ok(j.clone()),
        };
        let mut new = serde_json::Map::new();
        for (k, x) in o.iter().filter(|(k, _)| *k != "typeAnnotation") {
            new.insert(k.clone(), self.copy(x, c, needed)?);
        }
        if let Some(t) = self.linked.types.get(id(j)) {
            let t = self.inline(&self.literal(j).unwrap_or_else(|| t["type"].clone()))?;
            self.types.borrow_mut().insert(id(j), json!({ "type": t }));
        }
        let key = if j["kind"] == "app" { "opcode" } else { "name" };
        let Some(n) = j[key].as_str() else { return Ok(J::Object(new)) };
        let of = &self.linked.table[id(j)];
        let n = if matches!(str_of(j, "kind"), "name" | "app") {
            if of.is_null() { n.into() } else { self.meaning(of, c, needed)? }
        } else if n == "_" {
            n.into()
        } else {
            local(j) // a parameter, or a definition in a LET
        };
        new.insert(key.into(), n.into());
        Ok(J::Object(new))
    }

    fn plain(&self, module: &str) -> Option<usize> {
        self.found.get(&(module.to_string(), usize::MAX)).copied()
    }
    fn instance(&self, d: &J, c: usize) -> Option<usize> {
        self.found.get(&(id(d), c)).copied()
    }

    /// What an `export` in this context can mean: the instances of this module that are there, or else the module itself.
    fn exported(&self, export: &J, c: usize) -> Vec<usize> {
        let proto = &export["protoName"];
        let ds = self.linked.declarations(&self.contexts[c].module).iter();
        let uses: Vec<&J> = ds.filter(|d| d["protoName"] == *proto && d["kind"] != "export").collect();
        let instances = uses.iter().filter(|d| d["kind"] == "instance").filter_map(|d| self.instance(d, c));
        let plain = uses.is_empty() || uses.iter().any(|d| d["kind"] == "import");
        instances.chain(plain.then(|| self.plain(str_of(export, "protoName"))).flatten()).collect()
    }

    /// The contexts of `module` that this one is, or that it exports, maybe through others.
    fn owners(&self, module: &str, c: usize, all: &mut BTreeSet<usize>) {
        let own = &self.contexts[c].module;
        if own == module {
            all.insert(c);
            return;
        }
        for d in self.linked.declarations(own).iter().filter(|d| d["kind"] == "export") {
            self.exported(d, c).into_iter().for_each(|c| self.owners(module, c, all));
        }
    }

    /// The new name of what a name means, which becomes one of the `needed` definitions.
    fn meaning(&self, of: &J, c: usize, needed: &mut Needed) -> Result<String, Stop> {
        let n = str_of(of, "name");
        let Some((module, place)) = self.linked.places.get(&id(of)) else { return Ok(local(of)) };
        let from = &of["importedFrom"];
        let first = match from["kind"].as_str() {
            None => vec![c],
            Some("instance") => self.instance(from, c).into_iter().collect(),
            Some("import") => self.plain(str_of(from, "protoName")).into_iter().collect(),
            _ => self.exported(from, c),
        };
        let mut all = BTreeSet::new();
        first.into_iter().for_each(|c| self.owners(module, c, &mut all));
        let (Some(c), 1) = (all.pop_first(), all.len() + 1) else { return stop(format!("{n}, which can come from several modules")) };
        let name = format!("{c}::{n}");
        if needed.names.contains(&name) {
            return Ok(name);
        }
        let d = &self.linked.modules[module][*place];
        let (e, c) = match (str_of(d, "kind"), &self.contexts[c].instance) {
            ("def", _) => (&d["expr"], c),
            ("const", Some((values, parent))) => {
                let value = values.as_array().into_iter().flatten().find(|v| v[0]["name"] == n);
                let Some(v) = value else { return stop(format!("the constant {n} without a value")) };
                // It can be the name of an operator, which is no expression.
                if let Some(name) = v[1]["name"].as_str() {
                    let of = &self.linked.table[id(&v[1])];
                    return if of.is_null() { Ok(name.into()) } else { self.meaning(of, *parent, needed) };
                }
                (&v[1], *parent)
            }
            // The main module can get its values from --cinit.
            ("const", None) if c > 0 => return Err(Stop::Open(c)),
            (k, _) => return stop(format!("the {} {n}", if k == "var" { "variable" } else { "constant" })),
        };
        let e = self.copy(e, c, needed)?;
        // It is added after what it needs itself.
        needed.names.insert(name.clone());
        needed.declarations.push(json!({ "kind": "def", "name": name, "qualifier": "def", "expr": e }));
        Ok(name)
    }

    /// The type of a literal by its parts, which are copied already. `quint typecheck` leaves type variables in it if it is
    /// in an ASSUME.
    fn literal(&self, j: &J) -> Option<J> {
        if !has_variable(&self.linked.types[id(j)]["type"]) {
            return None;
        }
        let args = j["args"].as_array()?;
        let types = self.types.borrow();
        let of = |x: &J| types.get(&id(x)).map(|t| t["type"].clone());
        let first = args.first().and_then(of)?;
        match str_of(j, "opcode") {
            "List" => Some(json!({ "kind": "list", "elem": first })),
            "Set" => Some(json!({ "kind": "set", "elem": first })),
            "Tup" => {
                let fields = args.iter().enumerate().map(|(i, x)| Some(json!({ "fieldName": i.to_string(), "fieldType": of(x)? })));
                let fields = fields.collect::<Option<Vec<_>>>()?;
                Some(json!({ "kind": "tup", "fields": { "kind": "row", "fields": fields, "other": { "kind": "empty" } } }))
            }
            "Map" => {
                let pair = first["fields"]["fields"].as_array()?;
                Some(json!({ "kind": "fun", "arg": pair.first()?["fieldType"], "res": pair.get(1)?["fieldType"] }))
            }
            _ => None,
        }
    }

    /// A type with the meaning of each alias instead of its name.
    fn inline(&self, t: &J) -> Result<J, Stop> {
        Ok(match t {
            J::Array(a) => J::Array(a.iter().map(|x| self.inline(x)).collect::<Result<_, _>>()?),
            J::Object(o) => {
                if t["kind"] == "const" {
                    let of = &self.linked.table[id(t)];
                    let Some((m, place)) = self.linked.places.get(&id(of)) else {
                        return stop(format!("the type {}", str_of(t, "name")));
                    };
                    let meant = &self.linked.modules[m][*place]["type"];
                    return if meant.is_null() { Ok(t.clone()) } else { self.inline(meant) };
                }
                let new = o.iter().map(|(k, x)| Ok((k.clone(), self.inline(x)?)));
                J::Object(new.collect::<Result<_, Stop>>()?)
            }
            _ => t.clone(),
        })
    }
}

fn has_variable(t: &J) -> bool {
    match t {
        J::Array(a) => a.iter().any(has_variable),
        J::Object(o) => t["kind"] == "var" || o.values().any(has_variable),
        _ => false,
    }
}

/// A name that no other parameter or local definition has.
fn local(d: &J) -> String {
    format!("{}_{}", str_of(d, "name"), id(d))
}
