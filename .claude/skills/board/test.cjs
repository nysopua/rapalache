// 画面(page.html)を、偽のデータベースと偽のコメントで動かして確かめる。node test.cjs [--shot=フォルダ]。Playwrightが必要。
const { chromium } = require('playwright'), assert = require('node:assert/strict'), path = require('node:path');
const page = 'file://' + path.join(__dirname, 'page.html'), T = '2027-01-01T00:00:00Z';
const logs = (work, list) => Object.fromEntries(list.map((s, i) => { const [k, r, x] = s.split(':'), miss = k === 'miss' && x; return [`${work}-${i}`, { work, n: i + 1, t: T, k, ...(r && { r }), ...(miss ? { miss } : x && { by: x }), what: miss ? '見逃し' + miss : 'x' }]; }));
const PASS = ['make', 'known:pass', 'random:pass', 'third:pass'];
const one = (list, more) => ({ works: { a: { title: '作業A', state: 'moving', intent: 'i', ...more } }, log: logs('a', list), orders: {}, acks: {}, measures: {}, features: {} });

(async () => {
  const browser = await chromium.launch();
  const open = async (data, { width = 1100, can = 'available', reject, scale = 1 } = {}) => {
    const p = await browser.newPage({ viewport: { width, height: 900 }, deviceScaleFactor: scale, timezoneId: 'Asia/Tokyo' });
    p.on('pageerror', e => { throw e; });
    await p.route(/^https:/, r => r.abort());
    await p.addInitScript(([D, can, reject]) => {
      const subs = {}, sent = window.sent = [], tell = c => subs[c]?.({ docs: Object.entries(D[c] || {}).map(([id, v]) => ({ id, data: () => v })) });
      window.put = (c, id, v) => { D[c][id] = v; tell(c); };
      const db = D && { collection: c => ({ onSnapshot: f => { subs[c] = f; tell(c); } }), doc: q => ({ set: async v => { const [c, id] = q.split('/'); window.put(c, id, v); } }) };
      const comments = { canSendToClaude: async () => can, anchorFor: async () => ({ path: 'x', x: 0, y: 0 }), sendToClaude: async o => { if (reject) throw { code: reject }; sent.push(o); return { threadId: 'c1', commentId: 'd' }; } };
      window.claude = { use: async n => n === 'db' ? db : n === 'comments' ? comments : null };
    }, [data, can, reject]);
    await p.goto(page);
    await p.waitForFunction(() => !document.querySelector('#now').textContent.includes('読み込んで') && !document.querySelector('#link').textContent.includes('確かめて'));
    return p;
  };
  const verdict = async list => (await open(one(list))).locator('.v').innerText();
  const count = (p, text) => p.getByText(text).count(), stop = p => p.locator('#map [data-do=stop]');

  const tests = {
    '総合判定は検査の行だけで決まる': async () => {
      assert.equal(await verdict(PASS), '合格');
      assert.equal(await verdict(PASS.slice(0, 3)), '確認中');
      assert.equal(await verdict(['make', 'known:pass', 'random:fail', 'third:run']), '不合格');
      assert.equal(await verdict(['make', 'third:fail', 'third:pass', 'known:pass', 'random:pass']), '合格');
    },
    '知っている見逃しは、了承か解消まで、ただの合格にならない': async () => {
      assert.equal(await verdict([...PASS, 'miss:open:m']), '不合格');
      assert.equal(await verdict(['make', 'miss:open:m', 'known:pass']), '不合格');
      assert.equal(await verdict(['make', 'miss:open:m', 'make', 'known:pass']), '確認中');
      assert.equal(await verdict(['make', 'miss:open:m', ...PASS]), '不合格');
      assert.equal(await verdict(['make', 'miss:open:m', ...PASS, 'miss:gone:m']), '合格');
      assert.equal(await verdict([...PASS, 'miss:ok:m', 'miss:open:n']), '不合格');
      assert.equal(await verdict(['make', 'miss:ok:m', 'make', 'third:fail']), '不合格');
      const REST = PASS.slice(0, 3);
      assert.equal(await verdict([...REST, 'miss:open:m', 'third:fail:miss']), '不合格');
      assert.equal(await verdict([...REST, 'third:fail:miss', 'miss:ok:m']), '例外つき合格');
      assert.equal(await verdict([...REST, 'third:fail', 'miss:ok:m']), '不合格');
      assert.equal(await verdict(['make', 'known:pass', 'third:fail:miss', 'miss:ok:m']), '確認中');
      const p = await open(one([...PASS, 'merge', 'miss:ok:m']));
      assert.equal(await p.locator('.v').innerText(), '例外つき合格');
      assert.equal(await p.locator('.miss').innerText(), '残る見逃し: 見逃しm(了承済み)');
    },
    '直しが入ると、検査は未了に戻り、戻った回数が出る': async () => {
      const p = await open(one([...PASS.slice(0, 3), 'third:fail', ...PASS, 'make']));
      assert.equal(await p.locator('.v').innerText(), '確認中');
      assert.match(await p.locator('.pick').getAttribute('aria-label'), /既知検査: 未了、乱数検査: 未了、第三者検査: 未了/);
      assert.equal(await count(p, '2回'), 1);
    },
    '止めるは、コメントで届き、返事が来るまで済んだと言わない': async () => {
      const p = await open(one(PASS));
      await stop(p).click();
      await p.getByText('Claudeの返事を待っています').waitFor();
      const [m] = await p.evaluate(() => window.sent);
      assert.match(m.text, /「作業A」を止めてください。\n\(指示 a-\d+\)/);
      assert.equal(await stop(p).isDisabled(), true);
      const id = m.text.match(/指示 (.+)\)/)[1];
      await p.evaluate(id => window.put('acks', id, { s: 'got', t: new Date().toISOString(), what: '' }), id);
      assert.equal(await count(p, 'Claudeが受け取りました'), 1);
      await p.evaluate(id => { window.put('works', 'a', { title: '作業A', state: 'stopped' }); window.put('acks', id, { s: 'done', t: new Date().toISOString(), what: '' }); }, id);
      assert.equal(await p.locator('#map [data-do=go]').isEnabled(), true);
      await p.locator('#map [data-do=go]').click();
      await p.waitForFunction(() => window.sent.length === 2);
      assert.equal((await p.evaluate(() => window.sent[1])).threadId, 'c1');
    },
    '送れないときは、送ったと見せない': async () => {
      let p = await open(one(PASS), { can: 'no_session' });
      assert.equal(await stop(p).isDisabled(), true);
      assert.equal(await count(p, '受け取れるClaudeがいません'), 1);
      p = await open(one(PASS), { reject: 'claude_unavailable' });
      await stop(p).click();
      await p.getByText('送れたか確かめられません').waitFor();
      assert.equal(await count(p, '送りました'), 0);
    },
    '5分返事がなければ、知らせる': async () => {
      const p = await open({ ...one(PASS), orders: { o: { work: 'a', kind: 'stop', t: T } } });
      await p.locator('.pick').click();
      assert.equal(await count(p, 'まだ返事がありません'), 1);
    },
    'ひとことは、記録が更新されても消えず、送ると空になる': async () => {
      const p = await open(one(PASS));
      await p.locator('.pick').click();
      await p.fill('#say', '先にこちらを');
      await p.evaluate(() => window.put('log', 'z', { work: 'a', n: 99, k: 'make', t: '2027-01-02T00:00:00Z', what: 'y' }));
      assert.equal(await p.inputValue('#say'), '先にこちらを');
      await p.click('#send');
      await p.waitForFunction(() => document.querySelector('#say').value === '');
      assert.match((await p.evaluate(() => window.sent[0])).text, /作業A」について: 先にこちらを/);
    },
    'Apalacheと一致した件数は、mainの最後の測定から出る。機能の状態は路線から決まる': async () => {
      const rest = [{ name: '未対応', count: 60 }, { name: 'ほか', count: 8 }], F = (order, work) => ({ order, title: '機能' + order, tests: 2, ...(work && { work }) });
      const d = { ...one(PASS), features: { x: F(1, 'a'), y: F(2) }, measures: { m: { at: 'main', t: '2027-01-01T01:00:00Z', total: 259, match: 191, rest }, n: { at: 'PR 15', t: '2027-01-01T02:00:00Z', total: 259, match: 197 } } };
      const p = await open(d);
      assert.match(await p.innerText('.big'), /191 \/ 259件/);
      assert.deepEqual([await p.locator('.dots .on').count(), await p.locator('.dots .soon').count(), await p.locator('.dots i').count()], [191, 6, 259]);
      assert.equal(await p.innerText('#fh'), '足す機能2つのうち、済み0つ、作業中1つ');
      await p.evaluate(rest => { window.put('works', 'a', { title: '作業A', state: 'done' }); window.put('measures', 'o', { at: 'main', t: '2027-01-01T03:00:00Z', total: 259, match: 197, rest }); }, rest);
      assert.equal(await p.innerText('#fh'), '足す機能2つのうち、済み1つ、作業中0つ');
      assert.equal(await p.locator('.dots .soon').count(), 0);
      assert.equal(await count(p, '残りと合いません'), 1);
    },
    '長い字、HTMLでも崩れない': async () => {
      const long = '<img src=x onerror=alert(1)>' + 'A'.repeat(300), d = one(PASS, { title: long, state: 'waiting', ask: long, intent: long, untried: long });
      d.log['a-0'].what = d.log['a-0'].ref = long;
      d.features = { x: { order: 1, title: long, tests: 1, work: 'a' } }; d.measures = { m: { at: 'main', t: T, total: 9, match: 1, rest: [{ name: long, count: 8 }] } };
      for (const width of [360, 720, 1100]) {
        const p = await open(d, { width });
        await p.locator('.pick').click();
        assert.equal(await p.evaluate(() => document.documentElement.scrollWidth - innerWidth), 0);
        assert.equal(await p.locator('img').count(), 0);
      }
    },
    '済んだ作業だけのとき、何も動いていないとは言わず、いつの記録かを出す': async () => {
      let p = await open(one([...PASS, 'merge'], { state: 'done' }));
      assert.equal(await p.innerText('h1'), '記録されている作業は、すべて済んでいます');
      assert.match(await p.innerText('#last'), /最後の記録: 01-01 09:00.*まだ書かれていないかもしれません/);
      await p.evaluate(() => window.put('log', 'z', { work: 'a', n: 99, k: 'make', t: new Date().toISOString(), what: 'y' }));
      assert.match(await p.innerText('#last'), /\(0分前\)$/);
    },
    'これからの作業は、進めている数に入れず、2本まで出す': async () => {
      const d = one(PASS);
      for (const i of [1, 2, 3]) d.works['p' + i] = { title: 'これから' + i, state: 'planned', order: i };
      const p = await open(d);
      assert.match(await p.innerText('h1'), /1件をClaudeが進めています/);
      assert.equal(await p.locator('#map .lane').count(), 3);
      assert.equal(await p.locator('.v').count(), 1);
      await p.click('#more');
      assert.equal(await p.locator('#map .lane').count(), 4);
    },
    '記録がないとき、読めないとき': async () => {
      assert.match(await (await open({ works: {}, log: {}, orders: {}, acks: {}, measures: {}, features: {} })).innerText('h1'), /作業の記録がまだありません/);
      assert.match(await (await open(null)).innerText('h1'), /読めませんでした/);
    },
  };
  let failed = 0;
  await Promise.all(Object.entries(tests).map(async ([name, f]) => {
    try { await f(); console.log('ok      ' + name); } catch (e) { failed++; console.log('FAILED  ' + name + '\n' + e.message); }
  }));
  const shot = process.argv.find(a => a.startsWith('--shot='))?.slice(7);
  if (shot) for (const width of [375, 1100]) {
    const p = await open({ ...require(path.join(shot, 'seed.cjs')), orders: {}, acks: {} }, { width });
    await p.screenshot({ path: path.join(shot, width + '.png'), fullPage: true });
  }
  await browser.close();
  process.exit(failed ? 1 : 0);
})();
