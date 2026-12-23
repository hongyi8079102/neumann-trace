import Base
import Mathlib.Probability.Distributions.Gaussian.Real
noncomputable section
namespace SP24
open MeasureTheory Real ProbabilityTheory
set_option maxHeartbeats 1500000

theorem normal_cos (u t : ℝ) :
    (∫ x, cos (t*x) ∂(gaussianReal 0 (u^2/3).toNNReal)) = exp (-(u^2/3)*t^2/2) := by
  let g := gaussianReal 0 (u^2/3).toNNReal
  have hi : Integrable (fun x : ℝ => Complex.exp (t*x*Complex.I)) g := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp]
  have h := integral_re hi
  change (∫ x : ℝ, (Complex.exp (t*x*Complex.I)).re ∂g) =
    (∫ x : ℝ, Complex.exp (t*x*Complex.I) ∂g).re at h
  rw [← charFun_apply_real] at h
  unfold g at h
  rw [charFun_gaussianReal] at h
  simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  refine h.trans ?_
  rw [Real.coe_toNNReal _ (show 0 ≤ u^2/3 by positivity)]
  simp [Complex.exp_re, sq]
  ring_nf

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
theorem average_cos (p : Measure Y) [IsProbabilityMeasure p]
    (ν : Measure Z) [IsProbabilityMeasure ν] (u : Y → ℝ) (θ : Y → Z → ℝ)
    (hm : Measurable (Function.uncurry θ))
    (hg : ∀ y, ν.map (θ y) = gaussianReal 0 ((u y)^2/3).toNNReal) (t : ℝ) :
    (∫ y, exp (-((u y)^2/3)*t^2/2) ∂p) =
      ∫ z, ∫ y, cos (t*θ y z) ∂p ∂ν := by
  have h : Integrable (Function.uncurry (fun y z => cos (t*θ y z))) (p.prod ν) := by
    apply Integrable.of_bound ((measurable_const.mul hm).cos.aestronglyMeasurable) 1
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  rw [← integral_integral_swap h]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have hθ : Measurable (θ y) := hm.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [← normal_cos (u y) t,← hg y, integral_map hθ.aemeasurable (by fun_prop)]

theorem gaussian_phase (p : Measure Y) [IsProbabilityMeasure p]
    (ν : Measure Z) [IsProbabilityMeasure ν] (u : Y → ℝ) (θ : Y → Z → ℝ)
    (hm : Measurable (Function.uncurry θ)) (hu : Measurable u)
    (hg : ∀ y, ν.map (θ y) = gaussianReal 0 ((u y)^2/3).toNNReal)
    (a b : Z → ℝ)
    (ha : ∀ z, a z = ∫ y, cos (θ y z) ∂p)
    (hb : ∀ z, b z = ∫ y, cos (2*θ y z) ∂p) :
    (∫ y, phi (u y) ∂p) = ∫ z, 2*a z - b z ∂ν := by
  have hi (t : ℝ) : Integrable (fun y => exp (-((u y)^2/3)*t^2/2)) p := by
    apply Integrable.of_bound (by fun_prop) 1
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg _)) (by norm_num)
  have hz (t : ℝ) : Integrable (fun z => ∫ y, cos (t*θ y z) ∂p) ν := by
    have h : Integrable (Function.uncurry (fun y z => cos (t*θ y z))) (p.prod ν) := by
      apply Integrable.of_bound ((measurable_const.mul hm).cos.aestronglyMeasurable) 1
      exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
    exact h.integral_prod_right
  have e : ∀ x, phi x = 2*exp (-(x^2/3)*1^2/2)-exp (-(x^2/3)*2^2/2) := by
    intro x; unfold phi; ring_nf
  simp_rw [e]
  rw [integral_sub ((hi 1).const_mul _) (hi 2),integral_const_mul,
    average_cos p ν u θ hm hg 1, average_cos p ν u θ hm hg 2,
    ← integral_const_mul,← integral_sub ((hz 1).const_mul _) (hz 2)]
  simp_rw [ha,hb,one_mul]
end SP24
