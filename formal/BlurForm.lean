import NoiseAverage
import NoiseOverlap
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter
open scoped Topology
set_option maxHeartbeats 2700000
variable {d n : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]

def modeSum (z : EP d) := ∑ j ∈ Finset.range 3, stripeWeight j * (covScale d *
  (clipK z * ((π/rate d j)^((d:ℝ)/2) * exp (-‖z.1-z.2‖^2/(4*rate d j)))))

def densityModes (g : E d → ℝ) :=
  ∫ z, modeSum z * (g z.1 * g z.2) ∂(freqVol d).prod (freqVol d)
def densityEnergy (g : E d → ℝ) :=
  12/25 * (ballVol d * ∫ x, (g x)^2 ∂freqVol d) + densityModes g

theorem mode_cont (d : ℕ) : Continuous (modeSum (d:=d)) := by
  have c : Continuous (clipK (d:=d)) := clipped_cont
  unfold modeSum
  fun_prop

theorem mode_mass (s : ∀ᵐ p ∂μ, ‖p‖ < 1) :
    (∫ z, modeSum z ∂μ.prod μ) = firstThree μ := by
  have c : Continuous (clipK (d:=d)) := clipped_cont
  unfold modeSum firstThree pairHeat
  rw [integral_finset_sum]
  · simp only [integral_const_mul]
  · intro j _
    apply pair_integrable s
    fun_prop

theorem smooth_square (hn : 0 < n) (hm : 0 < noiseMass d n) (s : ∀ᵐ p ∂μ, ‖p‖ < 1) :
    ballVol d * (∫ x, (smoothDensity n μ x)^2 ∂freqVol d) ≤
    noiseLoss d n * pairHeat μ 1 (heatTime n) := by
  haveI := freq_finite d
  have k := isCompact_closedBall (0:E d) 1
  have a := freq_support s
  let H := fun (x : E d) (z : EP d) => blurDensity n z.1 x * blurDensity n z.2 x
  have j : Integrable (Function.uncurry H) ((freqVol d).prod (μ.prod μ)) := by
    apply compact_average (k.prod (k.prod k)) (pair_support (freq_support (freq_ae d)) (pair_support a a))
    unfold Function.uncurry H blurDensity noiseCut damp
    fun_prop
  have e (x : E d) : (smoothDensity n μ x)^2 = ∫ z, H x z ∂μ.prod μ :=
    (sq _).trans (integral_prod_mul (fun p => blurDensity n p x) (fun p => blurDensity n p x)).symm
  simp_rw [e]
  rw [integral_integral_swap j,pairHeat,← mul_assoc,← integral_const_mul,← integral_const_mul]
  refine integral_mono (j.integral_prod_right.const_mul _) (pair_integrable s ?_) ?_
  · simp only [Pi.one_apply]
    fun_prop
  · intro z
    simpa only [Pi.one_apply,one_mul] using blur_overlap hn hm z.1 z.2

theorem smooth_modes (hn : 0 < n) (hm : 0 < noiseMass d n) (s : ∀ᵐ p ∂μ, ‖p‖ < 1)
    {ε : ℝ} (e : ∀ x ∈ (freqClosed d ×ˢ freqClosed d), ∀ y ∈ (freqClosed d ×ˢ freqClosed d),
      dist x y ≤ 2/(n:ℝ) → dist (modeSum x) (modeSum y) ≤ ε) :
    densityModes (smoothDensity n μ) ≤ firstThree μ + ε := by
  haveI := freq_finite d
  have k := isCompact_closedBall (0:E d) 1
  have a := freq_support s
  have b := freq_support (freq_ae d)
  let H := fun (x z : EP d) => blurDensity n z.1 x.1 * blurDensity n z.2 x.2
  let F := fun (x z : EP d) => modeSum x * H x z
  have c := mode_cont d
  have j : Integrable (Function.uncurry F) (((freqVol d).prod (freqVol d)).prod (μ.prod μ)) := by
    apply compact_average ((k.prod k).prod (k.prod k)) (pair_support (pair_support b b) (pair_support a a))
    unfold Function.uncurry F H blurDensity noiseCut damp
    fun_prop
  have h (x : EP d) : modeSum x * (smoothDensity n μ x.1 * smoothDensity n μ x.2) =
      ∫ z, F x z ∂μ.prod μ := by
    unfold F H smoothDensity
    rw [integral_const_mul,integral_prod_mul (fun p => blurDensity n p x.1) (fun p => blurDensity n p x.2)]
  have t : (∫ z, modeSum z + ε ∂μ.prod μ) = firstThree μ + ε := by
    rw [integral_add (pair_integrable s c) (integrable_const _),mode_mass s]
    simp
  unfold densityModes
  simp_rw [h]
  rw [integral_integral_swap j,← t]
  apply integral_mono_ae j.integral_prod_right ((pair_integrable s c).add (integrable_const _))
  filter_upwards [prod_full s, pair_support a a] with z hz az
  have m : (∫ x, H x z ∂(freqVol d).prod (freqVol d)) = 1 := by
    unfold H
    rw [integral_prod_mul (blurDensity n z.1) (blurDensity n z.2),
      blur_unit hn hm hz.1,blur_unit hn hm hz.2,one_mul]
  have i : Integrable (fun x => H x z) ((freqVol d).prod (freqVol d)) := by
    apply compact_average (k.prod k) (pair_support b b)
    unfold H blurDensity noiseCut damp
    fun_prop
  calc
    _ ≤ ∫ x, (modeSum z + ε) * H x z ∂(freqVol d).prod (freqVol d) := by
      apply integral_mono_ae _ (i.const_mul _)
      · filter_upwards [pair_support b b] with x ax
        change modeSum x * H x z ≤ _
        by_cases h0 : H x z = 0
        · simp [h0]
        have ne := mul_ne_zero_iff.mp h0
        have l := (blur_near hn hz.1 ne.1).2
        have r := (blur_near hn hz.2 ne.2).2
        have g := e x ax z az (by rw [Prod.dist_eq];exact max_le l r)
        rw [Real.dist_eq] at g
        exact mul_le_mul_of_nonneg_right (by linarith [(le_abs_self _).trans g])
          (mul_nonneg (blur_range hn hm _ _).1 (blur_range hn hm _ _).1)
      · apply compact_average (k.prod k) (pair_support b b)
        unfold F H blurDensity noiseCut damp
        fun_prop
    _ = _ := by rw [integral_const_mul,m,mul_one];rfl

end PlaneWave
