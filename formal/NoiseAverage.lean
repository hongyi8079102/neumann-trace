import NoiseWindow
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter
open scoped Topology
set_option maxHeartbeats 450000
variable {d n : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]

abbrev freqClosed (d : ℕ) := Metric.closedBall (0:E d) 1

theorem blur_continuous (hn : 0 < n) (hm : 0 < noiseMass d n) (μ : Measure (E d))
    [IsProbabilityMeasure μ] : Continuous (smoothDensity n μ) := by
  have m (x : E d) : AEStronglyMeasurable (fun p => blurDensity n p x) μ := by
    have c : Continuous (fun p : E d => blurDensity n p x) := by
      unfold blurDensity noiseCut damp
      fun_prop
    exact c.aestronglyMeasurable
  have b (x : E d) : ∀ᵐ p ∂μ, ‖blurDensity n p x‖ ≤ stretch n^d / noiseMass d n := by
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (blur_range hn hm p x).1]
    exact (blur_range hn hm p x).2
  have c : ∀ᵐ p ∂μ, Continuous (fun x => blurDensity n p x) := by
    filter_upwards with p
    unfold blurDensity noiseCut damp
    fun_prop
  exact continuous_of_dominated (μ:=μ) (F:=fun x p : E d => blurDensity n p x)
    (bound:=fun _ : E d => stretch n^d/noiseMass d n) m b (integrable_const _) c

theorem compact_average {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (k : IsCompact S) (supp : ∀ᵐ p ∂ν, p ∈ S)
    {f : X → ℝ} (h : Continuous f) : Integrable f ν := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound h.aestronglyMeasurable C (supp.mono (fun x hx => b x hx))

theorem freq_support {ν : Measure (E d)} (s : ∀ᵐ p ∂ν, ‖p‖ < 1) :
    ∀ᵐ p ∂ν, p ∈ freqClosed d := by
  filter_upwards [s] with p hp
  simpa [freqClosed] using hp.le

theorem pair_support {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} [SFinite ν] [SFinite ρ]
    {S : Set X} {T : Set Y} (s : ∀ᵐ p ∂ν, p ∈ S) (t : ∀ᵐ p ∂ρ, p ∈ T) :
    ∀ᵐ z ∂ν.prod ρ, z ∈ S ×ˢ T :=
  (Measure.quasiMeasurePreserving_fst (ν:=ρ) |>.ae s).and (Measure.quasiMeasurePreserving_snd (μ:=ν) |>.ae t)

theorem smooth_unit (hn : 0 < n) (hm : 0 < noiseMass d n)
    (s : ∀ᵐ p ∂μ, ‖p‖ < 1) :
    (∫ x, smoothDensity n μ x ∂freqVol d) = 1 := by
  haveI := freq_finite d
  have j : Integrable (Function.uncurry fun x p : E d => blurDensity n p x) ((freqVol d).prod μ) := by
    apply Integrable.of_bound (C:=stretch n^d/noiseMass d n)
    · unfold Function.uncurry blurDensity noiseCut damp
      fun_prop
    filter_upwards with z
    change ‖blurDensity n z.2 z.1‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (blur_range hn hm z.2 z.1).1]
    exact (blur_range hn hm z.2 z.1).2
  unfold smoothDensity
  rw [integral_integral_swap j]
  calc
    _ = ∫ _ : E d, (1:ℝ) ∂μ := integral_congr_ae (s.mono fun _ hp => blur_unit hn hm hp)
    _ = 1 := by simp

omit [IsProbabilityMeasure μ] in
theorem smooth_outside (hn : 0 < n) (s : ∀ᵐ p ∂μ, ‖p‖ < 1)
    {x : E d} (hx : 1 ≤ ‖x‖) : smoothDensity n μ x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [s] with p hp
  by_contra h
  exact hx.not_gt (blur_near hn hp h).1

end PlaneWave
