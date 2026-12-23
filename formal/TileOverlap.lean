import Stripes
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter
set_option maxHeartbeats 1500000
variable {d : ℕ} {U V Q : Set (E d)} {I : Type}

def mark (U : Set (E d)) := U.indicator (1 : E d → ℝ)
def cross (U V : Set (E d)) (x : E d) := ∫ r, mark U r * mark V (r+x)
def joined (p : I → E d) (S : I → Set (E d)) := {x | ∃ i, x - p i ∈ S i}
def separate (p : I → E d) (Q : Set (E d)) : Prop :=
  ∀ x i j, x - p i ∈ Q → x - p j ∈ Q → i = j

theorem mark_nonneg (U : Set (E d)) (x : E d) : 0 ≤ mark U x := by
  by_cases a : x ∈ U <;> simp [mark,a]

theorem mark_mono (u : U ⊆ Q) (x : E d) : mark U x ≤ mark Q x := by
  by_cases a : x ∈ U
  · simp [mark,a,u a]
  · simpa [mark,a] using mark_nonneg Q x

theorem mark_int (u : MeasurableSet U) (h : volume U ≠ ⊤) : Integrable (mark U) := by
  exact (integrable_indicator_iff u).mpr (integrableOn_const h)

theorem cross_int (u : MeasurableSet U) (v : MeasurableSet V) (h : volume U ≠ ⊤) (x : E d) :
    Integrable (fun r => mark U r * mark V (r+x)) := by
  have e : (fun r => mark U r * mark V (r+x)) = ((fun r => r+x) ⁻¹' V).indicator (mark U) := by
    funext r
    by_cases a : r+x ∈ V <;> simp [mark,a,indicator]
  rw [e]
  exact (mark_int u h).indicator (v.preimage (by fun_prop))

theorem cross_mono (u : U ⊆ Q) (v : V ⊆ Q) (q : MeasurableSet Q)
    (h : volume Q ≠ ⊤) (x : E d) : |cross U V x| ≤ cross Q Q x := by
  have a (r : E d) := mul_nonneg (mark_nonneg U r) (mark_nonneg V (r+x))
  rw [cross,abs_of_nonneg (integral_nonneg a)]
  exact integral_mono_of_nonneg (Eventually.of_forall a) (cross_int q q h x)
    (Eventually.of_forall fun r => mul_le_mul (mark_mono u r) (mark_mono v _) (mark_nonneg _ _)
      (mark_nonneg _ _))

theorem cross_zero (u : MeasurableSet U) : cross U U 0 = volume.real U := by
  rw [← integral_indicator_one u]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by by_cases a : r ∈ U <;> simp [mark,a]

theorem cross_cov (u : MeasurableSet U) (x : E d) :
    covariogram U x = cross U U x / volume.real U := by
  rw [covariogram,SP24.overlap,integral_indicator_one u]
  rfl

theorem joined_open {p : I → E d} {S : I → Set (E d)} (h : ∀ i, IsOpen (S i)) :
    IsOpen (joined p S) := by
  rw [show joined p S = ⋃ i, (fun x => x-p i) ⁻¹' S i by ext; simp [joined]]
  exact isOpen_iUnion fun i => (h i).preimage (continuous_id.sub continuous_const)

variable [Fintype I]

theorem joined_mark {p : I → E d} {S : I → Set (E d)} (a : separate p Q)
    (s : ∀ i, S i ⊆ Q) (x : E d) :
    mark (joined p S) x = ∑ i, mark (S i) (x-p i) := by
  classical
  by_cases b : x ∈ joined p S
  · obtain ⟨j,hj⟩ := (show ∃ i, x-p i ∈ S i from b)
    rw [Finset.sum_eq_single j]
    · simp [mark,b,hj]
    · intro i _ ne
      have k : x-p i ∉ S i := fun hi => ne (a x i j (s i hi) (s j hj))
      simp [mark,k]
    · simp
  · have k (i) : x-p i ∉ S i := fun hi => b ⟨i,hi⟩
    simp [mark,b,k]

theorem joined_volume {p : I → E d} {S : I → Set (E d)} (a : separate p Q)
    (s : ∀ i, S i ⊆ Q) (o : ∀ i, IsOpen (S i)) (h : volume Q ≠ ⊤) :
    volume.real (joined p S) = ∑ i, volume.real (S i) := by
  have m (i) := mark_int (o i).measurableSet (measure_ne_top_of_subset (s i) h)
  rw [← integral_indicator_one (joined_open o).measurableSet]
  change (∫ x, mark (joined p S) x) = _
  simp_rw [joined_mark a s]
  rw [integral_finset_sum _ (fun i _ => (m i).comp_sub_right (p i))]
  exact Finset.sum_congr rfl fun i _ => (integral_sub_right_eq_self (mark (S i)) _).trans
    (integral_indicator_one (o i).measurableSet)

end Mosaic
