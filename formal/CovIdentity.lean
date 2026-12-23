import MovingSignal

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

def covariogram (Ω : Set (E d)) (z : E d) := SP24.overlap volume (Ω.indicator 1) (shift z)
def fits (Ω : Set (E d)) (R : ℝ) := ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x-y‖ < R

variable {Ω : Set (E d)} {R : ℝ}

theorem spatial_prob (a : Admissible Ω) : IsProbabilityMeasure (spatial Ω) :=
  cond_isProbabilityMeasure_of_finite (a.1.measure_pos volume a.2.1).ne'
    a.2.2.1.measure_lt_top.ne

theorem spatial_span (a : Admissible Ω) (s : fits Ω R) :
    ∀ᵐ v ∂(spatial Ω).prod (spatial Ω), ‖v.1-v.2‖ ≤ R := by
  letI := spatial_prob a
  have h : ∀ᵐ x ∂spatial Ω, x ∈ Ω := ae_cond_mem a.1.measurableSet
  exact (prod_full h).mono fun v hv => (s _ hv.1 _ hv.2).le

theorem cov_zero (a : Admissible Ω) (s : fits Ω R) {z : E d} (hz : R ≤ ‖z‖) :
    covariogram Ω z = 0 := by
  rw [covariogram,overlap_integral Ω a.1.measurableSet]
  apply integral_eq_zero_of_ae
  filter_upwards [show ∀ᵐ x ∂spatial Ω, x ∈ Ω from ae_cond_mem a.1.measurableSet] with x hx
  apply indicator_of_notMem
  intro h
  have t := s _ h _ hx
  rw [add_sub_cancel_left] at t
  exact hz.not_gt t

theorem shift_cov (a : Admissible Ω) (F : E d → ℝ) (x : E d) :
    (∫ z, Ω.indicator (1 : E d → ℝ) (x+z) * F z) =
      volume.real Ω * ∫ y, F (y-x) ∂spatial Ω := by
  have v : 0 < volume.real Ω := ENNReal.toReal_pos (a.1.measure_pos volume a.2.1).ne'
    a.2.2.1.measure_lt_top.ne
  unfold spatial ProbabilityTheory.cond
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← mul_assoc,
    show (volume Ω).toReal = volume.real Ω from rfl,mul_inv_cancel₀ v.ne',one_mul,
    ← integral_indicator a.1.measurableSet,← integral_add_left_eq_self
      (μ:=volume) (Ω.indicator (fun y => F (y-x))) x]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by by_cases h : x+z ∈ Ω <;> simp [h]

theorem cov_identity (a : Admissible Ω) (s : fits Ω R)
    {F : E d → ℝ} (c : Continuous F) {M : ℝ} (b : ∀ x, ‖F x‖ ≤ M) :
    Integrable (fun x => covariogram Ω x * F x) ∧
    (∫ z, covariogram Ω z * F z) =
      volume.real Ω * ∫ v, F (v.1-v.2) ∂(spatial Ω).prod (spatial Ω) := by
  haveI := spatial_prob a
  let H := fun (x z : E d) => Ω.indicator (1 : E d → ℝ) (x+z) * F z
  have nn := (norm_nonneg _).trans (b 0)
  have i : Integrable (Function.uncurry H) ((spatial Ω).prod volume) := by
    have j : Integrable ((Metric.ball (0:E d) R).indicator (fun _ => M)) :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
    have meas : Measurable (Ω.indicator (1 : E d → ℝ)) := measurable_const.indicator a.1.measurableSet
    refine ((integrable_const (1:ℝ)).mul_prod j).mono' ((meas.comp
      (measurable_fst.add measurable_snd)).mul (c.measurable.comp measurable_snd)).aestronglyMeasurable ?_
    have h : ∀ᵐ x ∂spatial Ω, x ∈ Ω := ae_cond_mem a.1.measurableSet
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with v hv
    by_cases hy : v.1+v.2 ∈ Ω
    · have hz := s _ hy _ hv
      rw [add_sub_cancel_left] at hz
      have hz' : v.2 ∈ Metric.ball (0:E d) R := by rw [Metric.mem_ball,dist_zero_right]; exact hz
      simpa [Function.uncurry,H,hy,hz'] using b v.2
    · simp only [Function.uncurry,H,indicator_of_notMem hy,zero_mul,norm_zero,one_mul]
      exact indicator_nonneg (fun _ _ => nn) _
  have j : Integrable (fun v : EP d => F (v.1-v.2)) ((spatial Ω).prod (spatial Ω)) :=
    Integrable.of_bound (by fun_prop) M (Eventually.of_forall fun v => b _)
  have e (z) : covariogram Ω z * F z = ∫ x, H x z ∂spatial Ω := by
    rw [covariogram,overlap_integral Ω a.1.measurableSet,← integral_mul_const]
  simp_rw [e]
  refine ⟨i.integral_prod_right,?_⟩
  rw [← integral_integral_swap i,integral_prod_symm _ j]
  simp only [H,shift_cov a,integral_const_mul]
end PlaneWave
