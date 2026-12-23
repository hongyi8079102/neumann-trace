import Smooth

noncomputable section
namespace PlaneWave
open MeasureTheory Real Filter ProbabilityTheory
open scoped RealInnerProductSpace NNReal
variable {d : ℕ}
set_option maxHeartbeats 1800000

theorem normal_translate (v : ℝ≥0) (b t : ℝ) :
    (∫ x, cos (b+t*x) ∂gaussianReal 0 v) = cos b * exp (-(v:ℝ)*t^2/2) := by
  have i : Integrable (fun x : ℝ => Complex.exp (↑(b+t*x)*Complex.I)) (gaussianReal 0 v) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Eventually.of_forall fun x => by simp [Complex.norm_exp]
  have h := integral_re i
  change (∫ x : ℝ, (Complex.exp (↑(b+t*x)*Complex.I)).re ∂gaussianReal 0 v) =
    (∫ x : ℝ, Complex.exp (↑(b+t*x)*Complex.I) ∂gaussianReal 0 v).re at h
  simp only [Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  simp_rw [Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]
  rw [integral_const_mul,← charFun_apply_real,charFun_gaussianReal]
  simp [Complex.mul_re, Complex.exp_re, Complex.exp_im, sq, neg_div]

def dampedCorr (Ω : Set (E d)) (lam a : ℝ) (h : E d) :=
  volume.real Ω * ∫ ξ, cos (angle ξ h) * exp (-a * radial lam ξ) ∂law Ω

def noise (d : ℕ) (lam s : ℝ) := isotropic d (s*lam).toNNReal
instance noise_probability (d : ℕ) (lam s : ℝ) : IsProbabilityMeasure (noise d lam s) :=
  isotropic_probability _ _

theorem damped_average (Ω : Set (E d)) [IsProbabilityMeasure (law Ω)]
    {lam a s : ℝ} (hl : 0 < lam) (ha : 0 ≤ a) (hs : 0 ≤ s) (h : E d) (t : ℝ) :
    (∫ z, dampedCorr Ω lam a (h+t • z) ∂noise d lam s) =
      dampedCorr Ω lam (a+s*t^2/2) h := by
  have i : Integrable (Function.uncurry fun z ξ =>
      cos (angle ξ (h+t • z)) * exp (-a * radial lam ξ)) ((noise d lam s).prod (law Ω)) := by
    apply Integrable.of_bound (by unfold Function.uncurry angle radial; fun_prop) 1
    refine Eventually.of_forall fun ⟨z,ξ⟩ => ?_
    simp only [Function.uncurry,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_one₀ (abs_cos_le_one _) (exp_pos _).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by unfold radial; positivity)))
  unfold dampedCorr
  rw [integral_const_mul,integral_integral_swap i]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  have m : Measurable (angle ξ) := (continuous_const.inner continuous_id).measurable
  have j := normal_translate (((s*lam).toNNReal:ℝ)*‖ξ‖^2).toNNReal (angle ξ h) t
  rw [← isotropic_projection,integral_map m.aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity)] at j
  have e (z : E d) : angle ξ (h+t • z) = angle ξ h + t * angle ξ z := by
    simp [angle,inner_add_right,real_inner_smul_right]
  simp_rw [e]
  rw [noise,integral_mul_const,j,mul_assoc,← exp_add]
  unfold radial
  ring_nf

def heatProfile (Ω : Set (E d)) (lam a : ℝ) := blur (noise d lam a) (Ω.indicator 1)

theorem heat_corr {Ω : Set (E d)} (ho : IsOpen Ω) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (h : E d) :
    corr (heatProfile Ω lam a) (heatProfile Ω lam a) h = dampedCorr Ω lam a h := by
  have one := fourier_overlap Ω ho h0 hf
  haveI := spectrum_probability Ω ho.measurableSet h0 hf one
  have p := indicator_profile ho.measurableSet hf
  have q := (blur_mass (noise d lam a) p).1
  have e (v : E d) : corr (Ω.indicator 1) (Ω.indicator 1) v = dampedCorr Ω lam 0 v := by
    simp only [dampedCorr,neg_zero,zero_mul,exp_zero,mul_one,← one]
    unfold SP24.overlap shift corr
    rw [integral_indicator_one ho.measurableSet,Measure.real,mul_div_cancel₀ _ (ENNReal.toReal_pos h0 hf).ne']
  have j (v : E d) : corr (Ω.indicator 1) (heatProfile Ω lam a) v =
      dampedCorr Ω lam (a/2) v := by
    unfold heatProfile
    rw [corr_blur _ p p]
    simp_rw [e]
    simpa using damped_average Ω hl le_rfl ha.le v 1
  unfold heatProfile at j
  unfold heatProfile
  rw [corr_blur _ q p]
  simp_rw [corr_reverse _ (Ω.indicator 1),j, show ∀ z : E d, -(h+z) = -h + -z from fun z => by abel]
  have k := damped_average Ω hl (show 0 ≤ a/2 by positivity) ha.le (-h) (-1)
  rw [show a/2 + a*(-1)^2/2 = a by ring] at k
  simpa [dampedCorr,angle,inner_neg_right] using k
end PlaneWave
