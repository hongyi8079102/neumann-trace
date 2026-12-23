import GaussianPair
import Taper

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000


def softEnergy (μ : Measure (E d)) (a : ℝ) := 12/25 * pairHeat μ 1 a + firstThree μ

theorem base_heat {Q : Set (E d)} {R a δ : ℝ} (ok : Admissible Q) (s : fits Q R)
    {μ : Measure (E d)} [IsProbabilityMeasure μ] (supp : ∀ᵐ p ∂μ, ‖p‖ < 1)
    (ha : 0 < a) (gap : (∫ x, |taper Q (damp a) x - damp a x|) ≤ δ) :
    pairHeat μ 1 a ≤ modelEnergy μ clipK (covariogram Q) + covScale d * δ := by
  have i : Integrable (1 : EP d → ℝ) (μ.prod μ) := integrable_const _
  have j := taper_int ok s (damp_int ha)
  have e := model_gap i j (damp_int ha) (C:=1)
    (fun x => by rw [plain_signal]; exact plain_bound _ _)
  rw [mul_one,damp_model continuous_one i ha] at e
  have t : modelEnergy μ 1 (taper Q (damp a)) ≤ modelEnergy μ 1 (covariogram Q) := by
    refine mul_le_mul_of_nonneg_left (integral_mono (cov_model_int j i)
      (cov_model_int (cov_int ok s) i) ?_) (covScale_nonneg _)
    intro x
    simp only [taper,plain_signal]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (cov_range ok x).1 ?_)
      (Complex.normSq_nonneg _)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  linarith only [(abs_le.mp e).1, t, cov_clip_lower ok s supp,
    mul_le_mul_of_nonneg_left gap (covScale_nonneg d)]

end PlaneWave
