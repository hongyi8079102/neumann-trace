import LowerClosed
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0
#check @PlaneWave.global_done
#check @PlaneWave.count_high
#check @PlaneWave.trace_high
run_cmd do
  let env ← getEnv
  for name in [``PlaneWave.global_done, ``PlaneWave.count_high, ``PlaneWave.trace_high] do
    let (_, s) := ((CollectAxioms.collect name).run env).run {}
    for ax in s.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax}"
    for i in [:4] do
      for k in [:5] do
        let row := Name.str `PlaneWave.Packed s!"test{i}{k}"
        unless s.visited.contains row do
          throwError m!"Missing row {row} in {name}"
    logInfo m!"{name} uses all 20 identities. No grid certificates. Axioms: {s.axioms}"
  for c in [`PlaneWave.dimension_2, `PlaneWave.dimension_3, `PlaneWave.replayG,
            `PlaneWave.passG, `PlaneWave.Mesh, `PlaneWave.lens_from_cover] do
    if env.contains c then throwError m!"Historical grid declaration loaded: {c}"
  for name in [``PlaneWave.middle_done, ``PlaneWave.count_all, ``PlaneWave.trace_all,
      ``PlaneWave.trace_lower] do
    let (_, s) := ((Lean.CollectAxioms.collect name).run env).run {}
    for ax in s.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax}"
    let start := if name == ``PlaneWave.middle_done then 4 else 2
    for d in [start:42] do
      let stem := if d < 10 then "pass0" else "pass"
      let proof := Name.str `PlaneWave.Projective (stem ++ toString d)
      unless s.visited.contains proof do throwError m!"Missing {proof} in {name}"
    if start == 2 then
      unless s.visited.contains ``PlaneWave.global_done do throwError m!"Missing high proof in {name}"
    logInfo m!"{name} uses polynomial proofs for {start} through 41. Axioms: {s.axioms}"
  logInfo "No legacy interval certificates loaded."
