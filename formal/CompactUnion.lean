import WeakCut
import L2Patch
noncomputable section
namespace Mosaic
open PlaneWave MeasureTheory Set Filter
set_option maxHeartbeats 1700000
variable {d : ℕ} {V W : Set (E d)}

theorem restore (v : MeasurableSet V) (w : MeasurableSet W) (u : State (V ∪ W)) :
    patch (V ∪ W) v Subset.rfl (part subset_union_left u) +
      patch (V ∪ W) (w.diff v) diff_subset (part subset_union_right u) = u := by
  apply Lp.ext
  refine (Lp.coeFn_add _ _).trans ?_
  have a := (ae_restrict_iff' (μ:=volume) v).mp (part_ae (subset_union_left : V ⊆ V ∪ W) u)
  have b := (ae_restrict_iff' (μ:=volume) w).mp (part_ae (subset_union_right : W ⊆ V ∪ W) u)
  filter_upwards [ae_restrict_mem (μ:=volume) (v.union w),ae_restrict_of_ae a,
    ae_restrict_of_ae b,patch_ae v Subset.rfl (part subset_union_left u),
    patch_ae (w.diff v) diff_subset (part subset_union_right u)] with x hx e f i j
  rw [Pi.add_apply,i,j]
  by_cases c : x ∈ V
  · simp [c,e c]
  · have t := hx.resolve_left c
    simp [c,t,f t]

theorem compact_union (v : MeasurableSet V) (w : MeasurableSet W)
    (a : CompactH1 V) (b : CompactH1 W) : CompactH1 (V ∪ W) := by
  intro M
  let F (p : State V × State W) := patch (V ∪ W) v Subset.rfl p.1 +
    patch (V ∪ W) (w.diff v) diff_subset p.2
  have c : Continuous F := ((patch_cont _ v Subset.rfl).comp continuous_fst).add
    ((patch_cont _ (w.diff v) diff_subset).comp continuous_snd)
  apply (((a M).prod (b M)).image c).closure_of_subset
  intro u hu
  exact ⟨(part subset_union_left u,part subset_union_right u),
    ⟨subset_closure (part_ball subset_union_left hu),subset_closure (part_ball subset_union_right hu)⟩,restore v w u⟩

end Mosaic
