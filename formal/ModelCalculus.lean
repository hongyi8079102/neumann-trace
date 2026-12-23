import CovEnergy

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

variable {μ : Measure (E d)} {k : EP d → ℝ} {F G : E d → ℝ}

theorem model_add (i : Integrable k (μ.prod μ)) (f : Integrable F) (g : Integrable G) :
    modelEnergy μ k (F+G) = modelEnergy μ k F + modelEnergy μ k G := by
  simp only [modelEnergy,Pi.add_apply,add_mul,integral_add (cov_model_int f i) (cov_model_int g i),
    mul_add]

theorem model_smul (μ : Measure (E d)) (k : EP d → ℝ) (a : ℝ) (F : E d → ℝ) :
    modelEnergy μ k (a • F) = a * modelEnergy μ k F := by
  simp only [modelEnergy,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  ring

theorem model_gap (i : Integrable k (μ.prod μ)) (f : Integrable F) (g : Integrable G)
    {C : ℝ} (h : ∀ x, ‖signal μ k x‖ ≤ C) :
    |modelEnergy μ k F - modelEnergy μ k G| ≤ covScale d * C * ∫ x, |F x-G x| := by
  have t : Integrable (fun x => |F x - G x|) := (f.sub g).abs
  rw [modelEnergy,modelEnergy,← mul_sub,abs_mul,abs_of_nonneg (covScale_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (covScale_nonneg _)
  rw [← integral_sub (cov_model_int f i) (cov_model_int g i), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((cov_model_int f i).sub (cov_model_int g i)).abs (t.const_mul C) ?_)
  intro x
  simp only [← sub_mul,abs_mul]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem clip_uniform (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ : Measure (E d), IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) →
      ∀ x, ‖signal μ clipK x‖ ≤ C := by
  have c := isCompact_closedBall (0:E d) 1
  obtain ⟨C,h⟩ := (c.prod c).exists_bound_of_continuousOn clipped_cont.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro ν hm supp x
  have i : Integrable clipK (ν.prod ν) := pair_integrable supp clipped_cont
  refine (signal_bound i x).trans ?_
  have q : (∫ z, ‖clipK z‖ ∂ν.prod ν) ≤ ∫ _z, |C| ∂ν.prod ν := by
    apply integral_mono_ae i.norm (integrable_const _)
    filter_upwards [prod_full supp] with z hz
    exact (h z ⟨by simpa using hz.1.le,by simpa using hz.2.le⟩).trans (le_abs_self _)
  simpa using q

theorem cov_int {Ω : Set (E d)} {R : ℝ} (a : Admissible Ω) (s : fits Ω R) :
    Integrable (covariogram Ω) := by
  simpa only [mul_one] using
    (cov_identity a s (continuous_const (y:=(1:ℝ))) (M:=1) (fun _ => by simp)).1

theorem cov_range {Ω : Set (E d)} (a : Admissible Ω) (x : E d) :
    0 ≤ covariogram Ω x ∧ covariogram Ω x ≤ 1 := by
  haveI := spatial_prob a
  rw [covariogram,overlap_integral Ω a.1.measurableSet]
  constructor
  · exact integral_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  · apply le_trans (le_abs_self _)
    have t := norm_integral_le_of_norm_le_const (μ:=spatial Ω)
      (f:=fun y => Ω.indicator (1:E d → ℝ) (y+x)) (C:=1)
      (Eventually.of_forall fun y => by by_cases h : y+x ∈ Ω <;> simp [h])
    simpa [Real.norm_eq_abs] using t
end PlaneWave
