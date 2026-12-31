// The step of the first module forgets z. Its constant has no value, but nothing that is checked uses it.
module wrong {
  const N: int
  var x: int
  var z: int
  action init = all { x' = 0, z' = 0 }
  action step = x' = x + 1
}

module fine {
  var y: int
  action init = y' = 0
  action step = y' = 1 - y
}
