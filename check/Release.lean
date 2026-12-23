import Audit
import Lean.Util.CollectAxioms

/- A successful library build is compatible with unresolved hypotheses.
   Require two closed theorems of the exact named target types. -/
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let targets := [(`PlaneWave.count_all, ``PlaneWave.CountingClaim),
                  (`PlaneWave.trace_bounds, ``PlaneWave.TraceClaim)]
  for (name, target) in targets do
    let some (.thmInfo thm) := env.find? name
      | logError m!"Missing theorem {name} : {target}"
        continue
    unless thm.type == mkConst target do
      logError m!"Expected {name} : {target}. Found {thm.type}"
      continue
    let (_, s) := ((CollectAxioms.collect name).run env).run {}
    for ax in s.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        logError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {target} depends on {s.axioms}"
