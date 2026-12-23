import CompactUnion
import FieldClosed
noncomputable section
namespace Mosaic
open PlaneWave MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 1500000
variable {d : ℕ}

def ConvexRellich (d : ℕ) : Prop :=
  ∀ V : Set (E d), Bornology.IsBounded V → IsOpen V → Convex ℝ V → CompactH1 V

theorem rellich_pieces (c : ConvexRellich d) : RellichPieces d := by
  rintro U h ⟨I,inst,P,rfl,g⟩
  have k (s : Finset I) : CompactH1 (⋃ i ∈ s, P i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      exact c ∅ Bornology.isBounded_empty isOpen_empty convex_empty
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact compact_union (g i).1.measurableSet
        (isOpen_iUnion fun j => isOpen_iUnion fun _ => (g j).1).measurableSet
        (c (P i) (h.subset (subset_iUnion P i)) (g i).1 (g i).2) ih
  simpa using k Finset.univ

theorem stripes_of_convex (hd : 2 ≤ d) (c : ConvexRellich d) : Nonempty (Stripes d) :=
  stripes_of_compact hd (rellich_pieces c)

theorem trace_of_convex (c : ∀ d, 2 ≤ d → ConvexRellich d) (num : Upper.witnessBound) :
    TraceClaim :=
  trace_of_compact (fun d hd => rellich_pieces (c d hd)) num

end Mosaic
