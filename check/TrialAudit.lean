import Audit
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0

-- Inspect the proof actually used by the unchanged release target.
run_cmd do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``PlaneWave.trace_bounds).run env).run {}
  for ax in s.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"Unexpected axiom {ax}"
  for name in [``PlaneWave.trace_lower, ``Rellich.stripes, ``PlaneWave.density_radial,
      ``Upper.scaled_dual, ``GlobalDual.dual_point, ``GlobalDual.model_error,
      ``GlobalDual.model_identity, ``GlobalDual.real_moments, ``GlobalDual.batch0,
      ``GlobalDual.batch1, ``GlobalDual.batch2, ``GlobalDual.low_check, ``GlobalDual.high_check,
      ``GlobalDual.norm_check, ``GlobalDual.score_check, ``GlobalDual.loss_check] do
    unless s.visited.contains name do throwError m!"Missing dependency {name}"
  for name in [``Upper.witnessBound, ``Upper.witness, ``Rellich.trace_of_witness] do
    if s.visited.contains name then throwError m!"Unexpected dependency {name}"
  logInfo "trace_bounds uses the radial limit, stripe construction, polynomial action and all three moment tests."
  logInfo "No dependence on the step witness, witnessBound or trace_of_witness."
  logInfo m!"Axioms: {s.axioms}"
