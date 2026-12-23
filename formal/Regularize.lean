import Domain
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/- Gaussian regularization in the angular-frequency convention of the paper. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real GaussianFourier
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}
set_option maxHeartbeats 2000000

def damp (a : ℝ) (x : E d) := exp (-a * ‖x‖^2)

theorem damp_int {a : ℝ} (ha : 0 < a) : Integrable (damp (d:=d) a) := by
  have h := integrable_cexp_neg_mul_sq_norm_add (show 0 < (a:ℂ).re from ha) 0 (0 : E d)
  unfold damp
  simpa [Complex.norm_exp,← Complex.ofReal_pow,neg_mul] using h.norm

theorem damp_cos {a : ℝ} (ha : 0 < a) (w : E d) :
    (∫ ξ, damp a ξ * cos ⟪ξ,w⟫) =
      (π/a)^((d:ℝ)/2) * exp (-‖w‖^2/(4*a)) := by
  have hp : 0 < (a:ℂ).re := ha
  let f := fun ξ : E d => Complex.exp (-(a:ℂ)*↑‖ξ‖^2+Complex.I*↑⟪w,ξ⟫)
  have eq (ξ : E d) : damp a ξ * cos ⟪ξ,w⟫ = (f ξ).re := by
    unfold f damp
    rw [Complex.exp_add,mul_comm Complex.I,real_inner_comm w ξ]
    simp [← Complex.ofReal_pow,Complex.mul_re,Complex.exp_re,Complex.exp_im]
  have h := integral_re (integrable_cexp_neg_mul_sq_norm_add hp Complex.I w)
  have z : (∫ ξ, f ξ) = (((π/a)^((d:ℝ)/2) * exp (-‖w‖^2/(4*a)):ℝ):ℂ) := by
    unfold f
    rw [integral_cexp_neg_mul_sq_norm_add hp, finrank_euclideanSpace_fin,
        Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    simp [Complex.I_sq]
  simp_rw [eq]
  change (∫ ξ, (f ξ).re) = (∫ ξ, f ξ).re at h
  rw [h,z,Complex.ofReal_re]

theorem power_cos (σ : Measure (E d)) [IsProbabilityMeasure σ] (ξ z : E d) :
    power σ ξ * cos ⟪ξ,z⟫ =
      ∫ p : E d × E d, cos ⟪ξ,z+p.1-p.2⟫ ∂σ.prod σ := by
  let f (p : E d × E d) := wave ξ (z+p.1-p.2)
  have hi : Integrable f (σ.prod σ) := by
    apply Integrable.of_bound (by unfold f wave; fun_prop) 1
    exact Filter.Eventually.of_forall fun p => by simp [f,wave,Complex.norm_exp]
  have h (p : E d × E d) : f p = wave ξ z * (wave ξ p.1 * conj (wave ξ p.2)) := by
    unfold f wave
    rw [← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
    congr 1
    simp only [inner_sub_right,inner_add_right,Complex.ofReal_add,Complex.ofReal_sub,
      map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have eq : (∫ p, f p ∂σ.prod σ) = wave ξ z * ↑(power σ ξ) := by
    simp_rw [h]
    rw [integral_const_mul,integral_prod_mul (wave ξ) (fun y => conj (wave ξ y))]
    unfold power
    rw [Complex.normSq_eq_conj_mul_self,← integral_conj]
    simp
  have r := integral_re hi
  change (∫ p, (f p).re ∂σ.prod σ) = (∫ p, f p ∂σ.prod σ).re at r
  rw [eq,Complex.mul_re] at r
  rw [mul_comm]
  simpa [f,wave,Complex.exp_ofReal_mul_I_re] using r.symm

theorem damp_pair (σ : Measure (E d)) [IsProbabilityMeasure σ] {a : ℝ} (ha : 0 < a) (z : E d) :
    (∫ ξ, damp a ξ * (power σ ξ * cos ⟪ξ,z⟫)) =
    (π/a)^((d:ℝ)/2) * ∫ x, ∫ y, exp (-‖z+x-y‖^2/(4*a)) ∂σ ∂σ := by
  let F := fun (ξ : E d) (p : E d × E d) => damp a ξ * cos ⟪ξ,z+p.1-p.2⟫
  have h : Integrable (Function.uncurry F) (volume.prod (σ.prod σ)) := by
    apply ((damp_int ha).mul_prod (integrable_const (μ:=σ.prod σ) (1:ℝ))).mono
      (by unfold Function.uncurry F damp; fun_prop)
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Function.uncurry,F,norm_mul,mul_one,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have j : Integrable (fun p : E d × E d => exp (-‖z+p.1-p.2‖^2/(4*a))) (σ.prod σ) := by
    apply Integrable.of_bound (by fun_prop) 1
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simp_rw [power_cos σ _ z]
  conv_lhs => enter [2, ξ]; rw [← integral_const_mul]
  change (∫ ξ, ∫ p, F ξ p ∂σ.prod σ) = _
  rw [integral_integral_swap h]
  have jj := integral_prod _ j
  simp only at jj
  rw [← jj]
  unfold F
  simp_rw [damp_cos ha,integral_const_mul]

theorem rescale_constant (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (π/(t^2/4))^((d:ℝ)/2) * π^((d:ℝ)/2) * t^d = (2*π)^d := by
  rw [← Real.mul_rpow (by positivity) pi_nonneg,
    show π/(t^2/4)*π = (2*π/t)^2 by field_simp; ring,
    ← Real.rpow_natCast_mul (by positivity), show (↑(2:ℕ):ℝ)*(d/2:ℝ) = d by push_cast; ring,
    Real.rpow_natCast, div_pow]
  field_simp

theorem translate_damp (Ω : Set (E d)) (hs : MeasurableSet Ω) {t : ℝ} (ht : 0 < t)
    (x : E d) :
    (∫ y, exp (-‖x-y‖^2/(4*(t^2/4))) ∂spatial Ω) =
      (volume.real Ω)⁻¹ * t^d *
        ∫ v, damp 1 v * Ω.indicator (1 : E d → ℝ) (x+t • v) := by
  let g := fun y : E d => exp (-‖x-y‖^2/(4*(t^2/4)))
  let f := Ω.indicator g
  have h := (volume : Measure (E d)).integral_comp_smul_of_nonneg
    (fun y => f (x+y)) t (hR:=ht.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul,integral_add_left_eq_self] at h
  have e (v : E d) : f (x+t • v) = damp 1 v * Ω.indicator (1 : E d → ℝ) (x+t • v) := by
    by_cases hv : x+t • v ∈ Ω
    · simp [f,g,hv,damp,norm_smul,abs_of_pos ht]
      field_simp
      ring
    · simp [f,hv]
  simp_rw [e] at h
  unfold f at h
  rw [integral_indicator hs] at h
  unfold spatial ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv,smul_eq_mul,h]
  change (volume.real Ω)⁻¹ * (∫ y in Ω, g y) = _
  rw [← mul_assoc, mul_assoc (volume.real Ω)⁻¹, mul_inv_cancel₀ (pow_ne_zero d ht.ne'),mul_one]

open SP24

theorem overlap_integral (Ω : Set (E d)) (hs : MeasurableSet Ω) (z : E d) :
    overlap volume (Ω.indicator 1) (shift z) =
      ∫ x, Ω.indicator (1 : E d → ℝ) (x+z) ∂spatial Ω := by
  unfold overlap spatial ProbabilityTheory.cond shift
  rw [integral_indicator_one hs,integral_smul_measure, ENNReal.toReal_inv,smul_eq_mul,
    ← integral_indicator hs, div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by by_cases hx : x ∈ Ω <;> simp [hx]

theorem regularized (Ω : Set (E d)) (hs : MeasurableSet Ω)
    (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) (z : E d) :
    (∫ ξ, damp (t^2/4) ξ * cos ⟪ξ,z⟫ ∂law Ω) =
      (π^((d:ℝ)/2))⁻¹ * ∫ v, damp 1 v *
        overlap volume (Ω.indicator 1) (shift (z+t • v)) := by
  haveI := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 hf
  have sp : IsProbabilityMeasure (spatial Ω) := this
  let f := Ω.indicator (1 : E d → ℝ)
  have m : Measurable f := measurable_const.indicator hs
  have H : Integrable (Function.uncurry (fun x v => damp 1 v * f (z+x+t • v)))
      ((spatial Ω).prod volume) := by
    apply ((integrable_const (μ:=spatial Ω) (1:ℝ)).mul_prod (damp_int zero_lt_one)).mono
      (by unfold Function.uncurry damp; fun_prop)
    refine Filter.Eventually.of_forall fun p => ?_
    by_cases h : z+p.1+t • p.2 ∈ Ω <;> simp [Function.uncurry,f,h]
  have M : Measurable (fun ξ => (scale Ω * power (spatial Ω) ξ).toNNReal) :=
    (measurable_const.mul (power_measurable _)).real_toNNReal
  have e (ξ : E d) : ((scale Ω * power (spatial Ω) ξ).toNNReal:ℝ) =
      scale Ω * power (spatial Ω) ξ :=
    Real.coe_toNNReal _ (mul_nonneg (by unfold scale; positivity) (Complex.normSq_nonneg _))
  unfold law fourierLaw weighted
  rw [integral_withDensity_eq_integral_smul M]
  have a : 0 < t^2/4 := by positivity
  have b (ξ : E d) : scale Ω * power (spatial Ω) ξ * (damp (t^2/4) ξ * cos ⟪ξ,z⟫) =
      scale Ω * (damp (t^2/4) ξ * (power (spatial Ω) ξ * cos ⟪ξ,z⟫)) := by ring
  simp only [NNReal.smul_def,smul_eq_mul,e,b]
  rw [integral_const_mul,damp_pair _ a]
  simp_rw [translate_damp Ω hs ht]
  rw [integral_const_mul,integral_integral_swap H]
  have h (v : E d) : (∫ x, damp 1 v * f (z+x+t • v) ∂spatial Ω) =
      damp 1 v * overlap volume (Ω.indicator 1) (shift (z+t • v)) := by
    rw [integral_const_mul,overlap_integral Ω hs]
    simp only [f,add_comm z,add_assoc]
  simp_rw [h]
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  congr 1
  have hp : 0 < volume.real Ω := ENNReal.toReal_pos h0 hf
  unfold scale
  rw [← rescale_constant d ht]
  field_simp
  ring
end PlaneWave
