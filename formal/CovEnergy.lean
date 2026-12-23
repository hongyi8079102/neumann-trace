import CovIdentity
import SignalAverage

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

def covScale (d : ℕ) := ballVol d / (2*π)^d
def clipK (z : EP d) := clipped z.1 z.2
def rawEnergy (Ω : Set (E d)) (μ : Measure (E d)) (k : EP d → ℝ) :=
  weyl Ω * ∫ z, k z * power (spatial Ω) (z.1-z.2) ∂μ.prod μ

def modelEnergy (μ : Measure (E d)) (k : EP d → ℝ) (F : E d → ℝ) :=
  covScale d * ∫ x, F x * signal μ k x

theorem covScale_nonneg (d : ℕ) : 0 ≤ covScale d :=
  div_nonneg measureReal_nonneg (by positivity)

theorem weyl_scale (Ω : Set (E d)) : weyl Ω = covScale d * volume.real Ω := by
  unfold weyl scale covScale
  ring

variable {Ω : Set (E d)} {R : ℝ} {μ : Measure (E d)} [IsProbabilityMeasure μ]

theorem cov_energy (a : Admissible Ω) (s : fits Ω R) (supp : ∀ᵐ p ∂μ, ‖p‖ < 1)
    {k : EP d → ℝ} (hk : Continuous k) :
    modelEnergy μ k (covariogram Ω) = rawEnergy Ω μ k := by
  haveI := spatial_prob a
  have i := pair_integrable supp hk
  have e := signal_translate (spatial Ω) hk i 0
  simp only [zero_add,inner_zero_right,cos_zero,mul_one] at e
  rw [modelEnergy,(cov_identity a s (signal_cont i) (signal_bound i)).2,e,
    rawEnergy,weyl_scale,mul_assoc]

theorem cov_clip (a : Admissible Ω) (s : fits Ω R) (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) :
    modelEnergy μ clipK (covariogram Ω) = clipEnergy Ω μ :=
  cov_energy a s supp clipped_cont

theorem plain_signal (μ : Measure (E d)) [IsProbabilityMeasure μ] (x : E d) :
    signal μ 1 x = power μ x := by
  have h := power_cos μ x 0
  rw [inner_zero_right,cos_zero,mul_one] at h
  rw [h]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp [real_inner_comm (z.1-z.2) x]

theorem plain_bound (μ : Measure (E d)) [IsProbabilityMeasure μ] (x : E d) :
    ‖power μ x‖ ≤ 1 := by
  rw [← plain_signal]
  simpa using signal_bound (μ:=μ) (k:=1) (integrable_const _) x

theorem cov_clip_lower (a : Admissible Ω) (s : fits Ω R) (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) :
    modelEnergy μ 1 (covariogram Ω) ≤ modelEnergy μ clipK (covariogram Ω) := by
  haveI := spatial_prob a
  rw [cov_clip a s supp,cov_energy a s supp continuous_one,rawEnergy,clipEnergy]
  apply mul_le_mul_of_nonneg_left _ (weyl_pos a).le
  simp only [Pi.one_apply,one_mul]
  apply integral_mono _ (box_int (spatial Ω) supp)
  · intro z
    exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (clipped_one z)
  · apply Integrable.of_bound ((power_measurable _).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable 1
    exact Eventually.of_forall fun z => plain_bound _ _

omit [IsProbabilityMeasure μ] in
theorem cov_model_int {k : EP d → ℝ} {F : E d → ℝ} (h : Integrable F)
    (i : Integrable k (μ.prod μ)) : Integrable (fun x => F x * signal μ k x) := by
  have p := h.norm.mul_const (∫ z, ‖k z‖ ∂μ.prod μ)
  apply p.mono' (h.1.mul (signal_cont i).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [Pi.mul_apply,norm_mul]; exact mul_le_mul_of_nonneg_left (signal_bound i x) (norm_nonneg _)
end PlaneWave
