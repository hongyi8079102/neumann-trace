import LocalLaw
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Metric Filter
open scoped Classical
set_option maxHeartbeats 1900000
variable {d : ℕ} {A : Type} [Fintype A] {Q : Set (E d)} {S : A → Set (E d)}
  {w : A → ℝ} {η : ℝ}

def joint (x : E d) := fill^2 + fill * stripeCorr x

/-- Only finite lists of sample locations. Diagonal pairs are included. -/
def BinaryField (d : ℕ) : Prop :=
  ∀ (I : Type) (_ : Fintype I) (p : I → E d),
    ∃ (A : Type) (_ : Fintype A) (w : A → ℝ) (bit : A → I → Prop), Law w ∧
      (∀ i, ∑ a, w a * (if bit a i then 1 else 0) = fill) ∧
      ∀ i j, ∑ a, w a * ((if bit a i then 1 else 0) * (if bit a j then 1 else 0)) =
        joint (p j - p i)

theorem joint_continuous (d : ℕ) : Continuous (joint (d:=d)) := by
  have s : Summable stripeWeight := summable_of_sum_range_le stripe_nonneg
    (fun n => (stripe_bound n).trans (sub_le_self 1 (by positivity)))
  have c : Continuous (stripeCorr (d:=d)) := by
    refine continuous_tsum (f:=fun j (x : E d) => harmonic j x)
      (fun j => by unfold harmonic damp;fun_prop) s ?_
    intro j x
    rw [Real.norm_eq_abs,abs_of_nonneg (harmonic_nonneg _ _)]
    apply mul_le_of_le_one_right (stripe_nonneg j)
    apply exp_le_one_iff.mpr
    have a : 0 ≤ rate d j := by unfold rate Coercive.Y;positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (sq_nonneg _)
  exact continuous_const.add (continuous_const.mul c)

theorem law_by_pairs (h : Tiles Q S w)
    (p : ∀ x, ∀ᵐ r ∂volume,
      |(∑ a, w a * (mark (S a) r * mark (S a) (r+x))) -
        joint x * (mark Q r * mark Q (r+x))| ≤ η * mark Q r) :
    LocalLaw Q S w η := by
  intro x
  have q := h.tile_open.measurableSet
  have v (a) := (cross_int (h.opened a).measurableSet (h.opened a).measurableSet
    (measure_ne_top_of_subset (h.inside a) h.finite) x).const_mul (w a)
  have k := norm_integral_le_of_norm_le ((mark_int q h.finite).const_mul η)
    (f:=fun r => (∑ a, w a * (mark (S a) r * mark (S a) (r+x))) -
      joint x * (mark Q r * mark Q (r+x))) (by simpa only [Real.norm_eq_abs] using p x)
  rw [Real.norm_eq_abs,integral_sub (integrable_finset_sum _ (fun a _ => v a))
    ((cross_int q q h.finite x).const_mul _),integral_finset_sum _ (fun a _ => v a)] at k
  simp only [integral_const_mul] at k
  rw [show (∫ r, mark Q r) = volume.real Q from integral_indicator_one q] at k
  rw [sub_sub,← add_mul]
  exact k

end Mosaic
