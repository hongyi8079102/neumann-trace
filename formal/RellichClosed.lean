import FiniteApprox
import ConvexTransfer
noncomputable section
namespace Rellich
open PlaneWave Mosaic

theorem convex_rellich (d : ℕ) : ConvexRellich d := by
  intro V h o c M
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(energy_totallyBounded h o c M).closure,isClosed_closure.isComplete⟩

theorem stripes (d : ℕ) (hd : 2 ≤ d) : Nonempty (Stripes d) :=
  stripes_of_convex hd (convex_rellich d)

theorem trace_of_witness (num : Upper.witnessBound) : TraceClaim :=
  trace_of_convex (fun d _ => convex_rellich d) num

end Rellich
