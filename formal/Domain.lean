import Lens
import Variational
import Lower

/-! The finite-volume, unit-threshold version. The remaining analytic inputs
are exposed as hypotheses of `weighted_domain`. In particular the law is defined
by the actual Fourier power. The final theorem obtains its mass from the
zero-shift overlap formula. -/
noncomputable section
namespace PlaneWave
open MeasureTheory SP24 Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff NNReal
set_option maxHeartbeats 1100000
variable {d : ℕ}

def ballVol (d : ℕ) : ℝ := volume.real (Metric.ball (0 : E d) 1)
def spatial (Ω : Set (E d)) := ProbabilityTheory.cond volume Ω
def scale (Ω : Set (E d)) : ℝ := volume.real Ω / (2*Real.pi)^d
def weyl (Ω : Set (E d)) : ℝ := ballVol d * scale Ω
def law (Ω : Set (E d)) := fourierLaw (spatial Ω) (scale Ω)
def shift (z x : E d) := x + z
def angle (ξ z : E d) : ℝ := ⟪ξ,z⟫

def PositiveSpace (Ω : Set (E d)) (s : ℕ) : Prop :=
  ∃ T : (Fin s → ℂ) →ₗ[ℂ] (E d → ℂ),
    (∀ z, ContDiff ℝ ∞ (T z)) ∧
    (∀ z, z ≠ 0 → 0 < energy (volume.restrict Ω) (T z)) ∧
    ∀ z w, T z =ᵐ[volume.restrict Ω] T w → z = w

theorem count_from_coordinates (Ω : Set (E d)) {N : ℕ}
    (trials : ∃ s : ℕ, 3617/5000 * weyl Ω < s ∧ PositiveSpace Ω s)
    (modes : ∀ (s : ℕ) (T : (Fin s → ℂ) →ₗ[ℂ] (E d → ℂ)), (∀ z, ContDiff ℝ ∞ (T z)) →
      ∃ P : (Fin s → ℂ) →ₗ[ℂ] (Fin N → ℂ),
        ∀ z, P z = 0 → energy (volume.restrict Ω) (T z) ≤ 0) :
    3617/5000 * weyl Ω < N := by
  obtain ⟨s,hs,T,smooth,pos,_⟩ := trials
  obtain ⟨P,hP⟩ := modes s T smooth
  exact hs.trans_le (Nat.cast_le.mpr (dimension_bound T pos P hP))

theorem traceWeight_pos (w : E d → ℝ≥0) (hw : Measurable w)
    [IsProbabilityMeasure (weighted w)] (h : ∀ p, w p ≠ 0 → ‖p‖ < 1) : 0 < traceWeight w := by
  let f := fun p : E d => 1-‖cut p‖^2
  have nonneg (p : E d) : 0 ≤ f p :=
    sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (cut_norm p) 2)
  have m : Measurable f := measurable_const.sub (cut_measurable.norm.pow_const 2)
  have hi : Integrable f (weighted w) := by
    apply Integrable.of_bound m.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg _)]
    exact sub_le_self _ (sq_nonneg _)
  have ae : ∀ᵐ p ∂weighted w, f p ≠ 0 := by
    apply (ae_withDensity_iff hw.coe_nnreal_ennreal).mpr
    refine Filter.Eventually.of_forall fun p hp => ?_
    have sub := h p (fun a => hp (by simp [a]))
    simp only [f,cut,if_pos sub.le]
    exact (sub_pos.mpr (by nlinarith [norm_nonneg p] : ‖p‖^2 < 1)).ne'
  have full : Function.support f =ᵐ[weighted w] Set.univ := by
    filter_upwards [ae] with p hp
    exact propext (iff_of_true hp (Set.mem_univ p))
  apply (integral_pos_iff_support_of_nonneg (f:=f) nonneg hi).mpr
  rw [measure_congr full,measure_univ]
  exact zero_lt_one

theorem spectrum_probability (Ω : Set (E d)) (hs : MeasurableSet Ω)
    (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (one : ∀ z, overlap volume (Ω.indicator 1) (shift z) = ∫ ξ, cos (angle ξ z) ∂law Ω) :
    IsProbabilityMeasure (law Ω) := by
  have iden : overlap volume (Ω.indicator 1) (shift 0) = 1 := by
    have eq : (fun x => Ω.indicator (1 : E d → ℝ) x * Ω.indicator 1 (shift 0 x)) =
        Ω.indicator (1 : E d → ℝ) := by
      funext x
      by_cases h : x ∈ Ω <;> simp [shift,h]
    unfold overlap
    rw [eq,integral_indicator_one hs]
    exact div_self (ENNReal.toReal_pos h0 hf).ne'
  have m := (one 0).symm.trans iden
  simp only [angle,inner_zero_right,Real.cos_zero,integral_const,smul_eq_mul,mul_one] at m
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp m⟩

theorem second_shift (Ω : Set (E d))
    (one : ∀ z, overlap volume (Ω.indicator 1) (shift z) = ∫ ξ, cos (angle ξ z) ∂law Ω)
    (z : E d) : overlap volume (Ω.indicator 1) (shift z ∘ shift z) =
        ∫ ξ, cos (2*angle ξ z) ∂law Ω := by
  have eq : shift z ∘ shift z = shift (z+z) := funext fun x => add_assoc x z z
  rw [eq,one]
  simp only [angle,inner_add_right,two_mul]

theorem lens_measurable (w : E d → ℝ≥0) (hw : Measurable w) (unitVol : ℝ) :
    Measurable (lensRatio w unitVol) := by
  let g := fun ξ p : E d => ((w p:ℝ) * (w (p-ξ):ℝ)) * (1-⟪p,p-ξ⟫)^2
  have cont : Continuous (fun z : E d × E d => (1-⟪z.2,z.2-z.1⟫)^2) := by fun_prop
  have m : Measurable (Function.uncurry g) :=
    ((hw.coe_nnreal_real.comp measurable_snd).mul
      (hw.coe_nnreal_real.comp (measurable_snd.sub measurable_fst))).mul cont.measurable
  have a : Measurable (lens w) :=
    (m.stronglyMeasurable.integral_prod_right (ν:=volume)).measurable
  exact measurable_const.mul a

theorem trials_of_mean (Ω : Set (E d)) [IsProbabilityMeasure (spatial Ω)]
    (w : E d → ℝ≥0) (hw : Measurable w) [IsProbabilityMeasure (weighted w)]
    (supp : ∀ p, w p ≠ 0 → ‖p‖ < 1)
    (avg : (∫ ξ, lensRatio w (ballVol d) ξ ∂law Ω) < 5000/3617)
    {k : ℕ} (hk : (k:ℝ) ≤ 3617/5000 * weyl Ω) : TrialAbove (spatial Ω) k := by
  have ht := traceWeight_pos w hw supp
  apply trial_above (spatial Ω) (weighted w) cut cut_measurable cut_norm ht
  let Q := ∫ p, ∫ q, Complex.normSq (kernel (spatial Ω) (cut p) (cut q)) ∂weighted w ∂weighted w
  have hQ : 0 ≤ Q := integral_nonneg (fun _ => integral_nonneg (fun _ => Complex.normSq_nonneg _))
  have r : weyl Ω * Q < (traceWeight w)^2 * (5000/3617) :=
    (change_of_variables (spatial Ω) w hw (fun p hp => (supp p hp).le) ht (ballVol d)
      (scale Ω) (div_nonneg measureReal_nonneg (pow_nonneg (by positivity) _))).trans_lt
      (mul_lt_mul_of_pos_left avg (sq_pos_of_pos ht))
  change (k:ℝ) * Q < (traceWeight w)^2
  linarith only [r,mul_le_mul_of_nonneg_right hk hQ]

theorem weighted_average (Ω : Set (E d)) (hs : MeasurableSet Ω)
    (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (w : E d → ℝ≥0) (hw : Measurable w)
    (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (u : E d → ℝ) (hu : Measurable u)
    (gauss : ∀ ξ, ν.map (angle ξ) = gaussianReal 0 ((u ξ)^2/3).toNNReal)
    (one : ∀ z, overlap volume (Ω.indicator 1) (shift z) = ∫ ξ, cos (angle ξ z) ∂law Ω)
    (ψ : E d → ℝ) (ips : Integrable ψ (law Ω))
    (μ₀ β : ℝ) (hm0 : 0 ≤ μ₀) (hm1 : μ₀ ≤ 1)
    (a b c : ℝ) (hc : 0 < c) (hheat : 8/9*b^2 ≤ (1-a)*c)
    (idψ : (∫ ξ, ψ ξ ∂law Ω) = a + 16/9*β*b - 8/9*β^2*c)
    (pointwise : ∀ ξ, lensRatio w (ballVol d) ξ <
      5000/3617 * ((1-μ₀) * phi (u ξ) + μ₀ * ψ ξ)) :
    (∫ ξ, lensRatio w (ballVol d) ξ ∂law Ω) < 5000/3617 := by
  haveI := spectrum_probability Ω hs h0 hf one
  have hI : Integrable (Ω.indicator (1 : E d → ℝ)) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hf)
  have binary (x : E d) : Ω.indicator (1 : E d → ℝ) x = 0 ∨ Ω.indicator (1 : E d → ℝ) x = 1 := by
    by_cases h : x ∈ Ω <;> simp [h]
  have mass : 0 < ∫ x, Ω.indicator (1 : E d → ℝ) x := by
    rw [integral_indicator_one hs]
    exact ENNReal.toReal_pos h0 hf
  have tr (z : E d) : MeasurePreserving (shift z) volume volume :=
    measurePreserving_add_right volume z
  have em (z : E d) : MeasurableEmbedding (shift z) := (Homeomorph.addRight z).measurableEmbedding
  have hθ : Measurable (Function.uncurry (angle (d:=d))) :=
    (continuous_fst.inner continuous_snd).measurable
  have hφ : (∫ ξ, phi (u ξ) ∂law Ω) ≤ 1 :=
    (gaussian_phase (law Ω) ν u angle hθ hu gauss _ _ one (second_shift Ω one)).trans_le
      (average_bound ν hI binary mass shift tr em)
  have hψ := idψ.trans_le (Lower.heat a b c β hc hheat)
  have nn (ξ : E d) : 0 ≤ lensRatio w (ballVol d) ξ :=
    mul_nonneg (div_nonneg measureReal_nonneg (sq_nonneg _))
      (integral_nonneg fun _ => mul_nonneg (mul_nonneg (NNReal.coe_nonneg _)
        (NNReal.coe_nonneg _)) (sq_nonneg _))
  exact Lower.comparison (law Ω) _ u ψ (lens_measurable w hw _) nn hu ips hφ hψ
    μ₀ hm0 hm1 pointwise

theorem positive_of_average (Ω : Set (E d)) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (w : E d → ℝ≥0) (hw : Measurable w) [IsProbabilityMeasure (weighted w)]
    (supp : ∀ p, w p ≠ 0 → ‖p‖ < 1)
    (avg : (∫ ξ, lensRatio w (ballVol d) ξ ∂law Ω) < 5000/3617) :
    ∃ s : ℕ, 3617/5000 * weyl Ω < s ∧ PositiveSpace Ω s := by
  haveI : IsProbabilityMeasure (spatial Ω) := cond_isProbabilityMeasure_of_finite h0 hf
  have hC : 0 ≤ scale Ω :=
    div_nonneg measureReal_nonneg (pow_nonneg (by positivity) _)
  have hW : 0 ≤ 3617/5000 * weyl Ω :=
    mul_nonneg (by norm_num) (mul_nonneg measureReal_nonneg hC)
  obtain ⟨s,T,hl,rest⟩ := on_set volume h0 hf
    (trials_of_mean Ω w hw supp avg (Nat.floor_le hW))
  exact ⟨s,Nat.lt_of_floor_lt hl,T,rest⟩

theorem weighted_domain (Ω : Set (E d)) (hs : MeasurableSet Ω)
    (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (w : E d → ℝ≥0) (hw : Measurable w) [IsProbabilityMeasure (weighted w)]
    (supp : ∀ p, w p ≠ 0 → ‖p‖ < 1)
    (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (u : E d → ℝ) (hu : Measurable u)
    (gauss : ∀ ξ, ν.map (angle ξ) = gaussianReal 0 ((u ξ)^2/3).toNNReal)
    (one : ∀ z, overlap volume (Ω.indicator 1) (shift z) = ∫ ξ, cos (angle ξ z) ∂law Ω)
    (ψ : E d → ℝ) (ips : Integrable ψ (law Ω))
    (μ₀ β : ℝ) (hm0 : 0 ≤ μ₀) (hm1 : μ₀ ≤ 1)
    (a b c : ℝ) (hc : 0 < c) (hheat : 8/9*b^2 ≤ (1-a)*c)
    (idψ : (∫ ξ, ψ ξ ∂law Ω) = a + 16/9*β*b - 8/9*β^2*c)
    (pointwise : ∀ ξ, lensRatio w (ballVol d) ξ <
      5000/3617 * ((1-μ₀) * phi (u ξ) + μ₀ * ψ ξ)) :
    ∃ s : ℕ, 3617/5000 * weyl Ω < s ∧ PositiveSpace Ω s := by
  have avg := weighted_average Ω hs h0 hf w hw ν u hu gauss one ψ ips μ₀ β hm0 hm1
    a b c hc hheat idψ pointwise
  exact positive_of_average Ω h0 hf w hw supp avg
end PlaneWave
