import Difference

/-! A probability density supported in the unit ball. The map `cut` changes
nothing on the support and is bounded everywhere, including null sets. -/
noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal
set_option maxHeartbeats 800000
variable {d : ℕ}
def cut (p : E d) : E d := if ‖p‖ ≤ 1 then p else 0

theorem cut_measurable : Measurable (cut (d:=d)) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

theorem cut_norm (p : E d) : ‖cut p‖ ≤ 1 := by
  unfold cut
  split
  · assumption
  · simp

def lens (w : E d → ℝ≥0) (ξ : E d) : ℝ :=
  ∫ p, ((w p:ℝ)*(w (p-ξ):ℝ))*(1-⟪p,p-ξ⟫)^2

def traceWeight (w : E d → ℝ≥0) : ℝ :=
  ∫ p, 1 - ‖cut p‖^2 ∂weighted w

def lensRatio (w : E d → ℝ≥0) (ω : ℝ) (ξ : E d) : ℝ :=
  ω / (traceWeight w)^2 * lens w ξ

def fourierLaw (σ : Measure (E d)) (C : ℝ) : Measure (E d) :=
  weighted (fun ξ => (C * power σ ξ).toNNReal)

theorem sq_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : X → X → ℂ) (m : Measurable (Function.uncurry A)) (b : ∀ x y, ‖A x y‖ ≤ 2) :
    Integrable (Function.uncurry (fun p q => Complex.normSq (A p q))) (μ.prod μ) := by
  have h : Measurable (Function.uncurry (fun p q => Complex.normSq (A p q))) :=
    Complex.continuous_normSq.measurable.comp m
  apply Integrable.of_bound h.aestronglyMeasurable ((2:ℝ)^2)
  refine Filter.Eventually.of_forall fun z => ?_
  change ‖Complex.normSq (A z.1 z.2)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (b _ _) 2

theorem lens_integral (σ : Measure (E d)) [IsProbabilityMeasure σ]
    (w : E d → ℝ≥0) (hw : Measurable w) [IsProbabilityMeasure (weighted w)]
    (supp : ∀ p, w p ≠ 0 → ‖p‖ ≤ 1) :
    (∫ p, ∫ q, Complex.normSq (kernel σ (cut p) (cut q)) ∂weighted w ∂weighted w) =
    ∫ ξ, power σ ξ * lens w ξ := by
  let A := fun p q => kernel σ (cut p) (cut q)
  have m : Measurable (Function.uncurry A) :=
    pull_measurable _ (kernel_measurable σ) cut cut_measurable
  have b (p q) : ‖A p q‖ ≤ 2 := kernel_bound σ (cut_norm p) (cut_norm q)
  refine (difference_integral w hw _ (sq_integrable (weighted w) A m b)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  unfold lens
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : w p = 0
  · simp [hp]
  by_cases hq : w (p-ξ) = 0
  · simp [hq]
  simp only [A,cut,if_pos (supp p hp),if_pos (supp (p-ξ) hq),factor,sub_sub_cancel]
  ring

theorem change_of_variables (σ : Measure (E d)) [IsProbabilityMeasure σ]
    (w : E d → ℝ≥0) (hw : Measurable w) [IsProbabilityMeasure (weighted w)]
    (supp : ∀ p, w p ≠ 0 → ‖p‖ ≤ 1) (ht : 0 < traceWeight w)
    (ω C : ℝ) (hc : 0 ≤ C) :
    (ω * C) * (∫ p, ∫ q, Complex.normSq (kernel σ (cut p) (cut q)) ∂weighted w ∂weighted w) =
    (traceWeight w)^2 * ∫ ξ, lensRatio w ω ξ ∂fourierLaw σ C := by
  have m : Measurable (fun ξ => (C * power σ ξ).toNNReal) :=
    (measurable_const.mul (power_measurable σ)).real_toNNReal
  have eq (ξ) : ((C * power σ ξ).toNNReal:ℝ) = C * power σ ξ :=
    Real.coe_toNNReal _ (mul_nonneg hc (Complex.normSq_nonneg _))
  rw [lens_integral σ w hw supp]
  unfold fourierLaw weighted
  rw [integral_withDensity_eq_integral_smul m, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [NNReal.smul_def,smul_eq_mul,eq,lensRatio]
  field_simp
  ring
end PlaneWave
