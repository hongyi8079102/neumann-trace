import HighPolar
import GaussMoments

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3600000
variable {d : ℕ}

theorem section_weight_nonnegative (d : ℕ) (u v t : ℝ) :
    0 ≤ sectionWeight d u v t * sectionDensity d (sectionQ u v t) := by
  have a := window_nonneg d t
  have b := window_nonneg d (t+2*u*v)
  unfold sectionWeight sectionDensity
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) a) b) (Real.rpow_nonneg (le_max_right _ _) _)

theorem section_dominated (hd : 42 ≤ d) {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (ht : 0 < t)
    {k : ℝ} (hk : min 1 (densityPoly (1/d) (sectionQ u v t)) ≤ k) :
    (bandReserve (1/d)*sectionFactor d) *
        (sectionWeight d u v t * sectionDensity d (sectionQ u v t)) ≤
      (gaussianFactor (offset d)*exp (-(u^2/2))) * (gaussianTerm (offset d) u 0 (v,t)*k) := by
  let q := sectionQ u v t
  have hq : 0 ≤ q := by unfold q sectionQ; positivity
  have a : 0 ≤ sectionWeight d u v t :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (window_nonneg _ _)) (window_nonneg _ _)
  have e := (section_estimate hd hq).trans
    (mul_le_mul_of_nonneg_left hk (by unfold gaussianFactor; positivity))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left e a).trans_eq ?_
  have b : exp (-(q/2)) = exp (-(u^2/2))*exp (-v^2/2-u*v-t) := by
    rw [← exp_add]
    congr 1
    unfold q sectionQ
    ring
  rw [b,sectionWeight,window_high hd ht,window_high hd (show 0 < t+2*u*v by positivity)]
  dsimp [gaussianTerm,gaussianWeight]
  ring

theorem gaussian_comparison [NeZero d] (hd : 42 ≤ d) {y : ℝ} (hy : 0 ≤ y)
    (K : ℝ → ℝ) (hk : ∀ q, min 1 (densityPoly (1/d) q) ≤ K q)
    (hi : Integrable (fun x => gaussianTerm (offset d) (√y) 0 x *
      K (sectionQ (√y) x.1 x.2)) quadrant) :
    bandReserve (1/d)*scalarLens d y ≤ gaussianFactor (offset d)*exp (-(y/2)) *
      ∫ x, gaussianTerm (offset d) (√y) 0 x * K (sectionQ (√y) x.1 x.2) ∂quadrant := by
  let A := bandReserve (1/d)*sectionFactor d
  let B := gaussianFactor (offset d)*exp (-(y/2))
  have pa : 0 ≤ A := mul_nonneg
    (reserve_positive (by positivity) (band_parameters hd).2.2).le (section_factor_nonneg hd)
  rw [high_polar hd hy,← mul_assoc,integral_prod _ hi,← integral_const_mul,← integral_const_mul]
  apply integral_mono_of_nonneg _ (hi.integral_prod_left.const_mul B)
  · filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with v i hv
    unfold sectionLine
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_of_nonneg _ (i.const_mul B)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := section_dominated hd (sqrt_nonneg y) (mem_Ioi.mp hv) (mem_Ioi.mp ht)
        (hk (sectionQ (√y) v t))
      rw [sq_sqrt hy] at h
      exact h
    · exact Filter.Eventually.of_forall fun t => mul_nonneg pa (section_weight_nonnegative _ _ _ _)
  · exact Filter.Eventually.of_forall fun v =>
      mul_nonneg pa (integral_nonneg fun t => section_weight_nonnegative _ _ _ _)
end PlaneWave
