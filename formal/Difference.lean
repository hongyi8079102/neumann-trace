import Trial
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The Fourier factor of the kernel and the change of variables ξ = p - q. -/
noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate ENNReal NNReal
set_option maxHeartbeats 650000
variable {d : ℕ}

def power (σ : Measure (E d)) (ξ : E d) : ℝ :=
  Complex.normSq (∫ x, conj (wave ξ x) ∂σ)

def weighted (w : E d → ℝ≥0) : Measure (E d) :=
  volume.withDensity (fun x => (w x : ℝ≥0∞))

theorem phase_difference (p q x : E d) :
    conj (wave p x) * wave q x = conj (wave (p-q) x) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [inner_sub_left,Complex.ofReal_sub,map_mul,map_sub,Complex.conj_ofReal,
    Complex.conj_I]
  ring

theorem factor (σ : Measure (E d)) (p q : E d) :
    Complex.normSq (kernel σ p q) = (1-⟪p,q⟫)^2 * power σ (p-q) := by
  unfold kernel density power
  simp_rw [phase_difference]
  rw [integral_const_mul,Complex.normSq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.normSq_ofReal, sq]

theorem measurable_section {X : Type*} [MeasurableSpace X] (K : X → X → ℂ)
    (m : Measurable (Function.uncurry K)) (y : X) :
    Measurable (fun x => Complex.normSq (K x y)) :=
  Complex.continuous_normSq.measurable.comp (m.comp (measurable_id.prodMk measurable_const))

theorem power_measurable (σ : Measure (E d)) [IsFiniteMeasure σ] :
    Measurable (power σ) := by
  have eq : (fun ξ => Complex.normSq (kernel σ ξ 0)) = power σ := by
    funext ξ
    rw [factor]
    simp
  rw [← eq]
  exact measurable_section _ (kernel_measurable σ) 0

theorem difference_integral (w : E d → ℝ≥0) (hw : Measurable w) [IsFiniteMeasure (weighted w)]
    (g : E d → E d → ℝ) (hg : Integrable (Function.uncurry g) ((weighted w).prod (weighted w))) :
    (∫ p, ∫ q, g p q ∂weighted w ∂weighted w) =
    ∫ ξ, ∫ p, ((w p:ℝ) * (w (p-ξ):ℝ)) * g p (p-ξ) := by
  let μ : Measure (E d) := volume
  let G (p q : E d) := ((w p:ℝ) * (w q:ℝ)) * g p q
  let W := fun z : E d × E d => (w z.1:ℝ≥0∞) * (w z.2:ℝ≥0∞)
  have m : Measurable W :=
    (hw.coe_nnreal_ennreal.comp measurable_fst).mul (hw.coe_nnreal_ennreal.comp measurable_snd)
  have fin : ∀ᵐ z ∂μ.prod μ, W z < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  have prod : (weighted w).prod (weighted w) = (μ.prod μ).withDensity W :=
    prod_withDensity hw.coe_nnreal_ennreal hw.coe_nnreal_ennreal
  have int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [prod] at hg
    have a := (integrable_withDensity_iff_integrable_smul' m fin).mp hg
    simpa only [Function.uncurry,W,ENNReal.toReal_mul,ENNReal.coe_toReal,smul_eq_mul,G] using a
  have shear : MeasurePreserving (fun z : E d × E d => (z.1,z.1-z.2)) (μ.prod μ) (μ.prod μ) := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_prod_add μ μ).comp
      ((MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ))
  have swap : Integrable (Function.uncurry (fun p ξ => G p (p-ξ))) (μ.prod μ) :=
    (shear.integrable_comp int.aestronglyMeasurable).mpr int
  calc
    _ = ∫ z, Function.uncurry g z ∂(weighted w).prod (weighted w) := integral_integral hg
    _ = ∫ z, Function.uncurry G z ∂μ.prod μ := by
      rw [prod,integral_withDensity_eq_integral_toReal_smul m fin]
      simp only [Function.uncurry,W,ENNReal.toReal_mul,ENNReal.coe_toReal,smul_eq_mul,G]
    _ = ∫ p, ∫ q, G p q ∂μ ∂μ := integral_prod _ int
    _ = ∫ p, ∫ ξ, G p (p-ξ) ∂μ ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun p =>
        (integral_sub_left_eq_self (G p) μ p).symm)
    _ = _ := integral_integral_swap swap
end PlaneWave
