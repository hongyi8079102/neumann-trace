import CovEnergy
import WindowBound

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

theorem window_error {R δ : ℝ} {F J g : E d → ℝ} (c : Continuous g)
    (i : Integrable (fun x => F x * g x)) (j : Integrable (fun x => J x * g x))
    (h : ∀ x, |F x-J x| ≤ δ) (out : ∀ x, R ≤ ‖x‖ → F x = J x) :
    |(∫ x, F x*g x) - ∫ x, J x*g x| ≤ δ * ∫ x in Metric.ball 0 R, |g x| := by
  have t : IntegrableOn (fun x => |g x|) (Metric.ball 0 R) :=
    (c.abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  rw [← integral_sub i j,← integral_const_mul,← integral_indicator measurableSet_ball]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono (i.sub j).abs ((integrable_indicator_iff measurableSet_ball).mpr
      (t.const_mul δ)) ?_)
  intro x
  simp only [← sub_mul,abs_mul]
  by_cases u : x ∈ Metric.ball (0:E d) R
  · rw [indicator_of_mem u]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  · rw [indicator_of_notMem u,out x (by simpa [Metric.mem_ball] using u)]
    simp

theorem cov_stability (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)) (μ : Measure (E d)) (F : E d → ℝ) (R B δ : ℝ),
      Admissible Ω → IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) →
      fits Ω R → volume.real (Metric.ball (0:E d) (2*R)) ≤ B * volume.real Ω →
      Integrable F → (∀ x, R ≤ ‖x‖ → F x = 0) → 0 ≤ δ →
      (∀ x, |covariogram Ω x - F x| ≤ δ) →
      |clipEnergy Ω μ - modelEnergy μ clipK F| ≤ δ * C * B * clipEnergy Ω μ := by
  obtain ⟨C,hc,b⟩ := separated_window (clipped_separated (d:=d))
  refine ⟨C,hc,?_⟩
  intro Ω μ F R B δ a hm supp s hv i ho hd gap
  haveI := spatial_prob a
  have k : Integrable clipK (μ.prod μ) := pair_integrable supp clipped_cont
  have c := signal_cont k
  have h := window_error c (cov_identity a s c (signal_bound k)).1 (cov_model_int i k)
    gap (fun x hx => (cov_zero a s hx).trans (ho x hx).symm)
  have w := b (spatial Ω) μ (spatial_prob a) hm supp R (spatial_span a s)
  have p := box_nonneg (spatial Ω) μ
  have e := w.trans (mul_le_mul_of_nonneg_right hv (mul_nonneg hc p))
  have r := h.trans (mul_le_mul_of_nonneg_left e hd)
  have t : clipEnergy Ω μ = covScale d * volume.real Ω * boxEnergy (spatial Ω) μ := by
    rw [clipEnergy,weyl_scale]; rfl
  conv_lhs => rw [← cov_clip a s supp]
  rw [modelEnergy,modelEnergy,← mul_sub,abs_mul,abs_of_nonneg (covScale_nonneg _),t]
  refine (mul_le_mul_of_nonneg_left r (covScale_nonneg d)).trans_eq ?_
  ring
end PlaneWave
