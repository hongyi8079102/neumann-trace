import SphereRows
import PolarSlice

noncomputable section
namespace PlaneWave
open MeasureTheory Metric Real Set
set_option maxHeartbeats 1500000
variable {m : ℕ}

theorem cone_integral (F : ℝ → ℝ) :
    (∫ x in ball (0 : E (m+1)) 1, F (x 0/‖x‖)) =
    (∫ u, F ((u:E (m+1)) 0) ∂surface (m+1)) * (1/((m:ℝ)+1)) := by
  let X := E (m+1)
  let one : Ioi (0:ℝ) := ⟨1,mem_Ioi.mpr one_pos⟩
  let g := (Iio one).indicator (fun _ => (1:ℝ))
  have u : (∫ t, g t ∂Measure.volumeIoiPow m) = 1/((m:ℝ)+1) := by
    unfold g
    rw [integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
      Measure.volumeIoiPow_apply_Iio]
    simp [one]; positivity
  let f := (ball (0 : X) 1).indicator (fun x : E (m+1) => F (x 0/‖x‖))
  have eq (x : ({0}ᶜ : Set X)) :
      f x.1 = F (((homeomorphUnitSphereProd X x).1:X) 0) * g (homeomorphUnitSphereProd X x).2 := by
    change f x.1 = F ((‖x.1‖⁻¹ • x.1) 0) * g ⟨‖x.1‖,_⟩
    simp [f,g,indicator,one,mem_ball,div_eq_inv_mul]; rfl
  have t := (volume : Measure X).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin,Nat.add_sub_cancel] at t
  rw [← u,← integral_prod_mul,← t.integral_comp (Homeomorph.measurableEmbedding _)]
  simp_rw [← eq]
  rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton,
    ← integral_indicator measurableSet_ball]

def sectionValue (F : ℝ → ℝ) (x s : ℝ) := if s < 1 then F (x/√s) else 0

theorem sphere_slice [NeZero m] {F : ℝ → ℝ} (c : Continuous F) (b : ∀ u, ‖F u‖ ≤ 1) :
    (∫ u, F ((u:E (m+1)) 0) ∂surface (m+1)) * (1/((m:ℝ)+1)) =
    axialIntegral m (sectionValue F) := by
  rw [← cone_integral,← integral_indicator measurableSet_ball]
  have h : IntegrableOn (fun x : E (m+1) => F (x 0/‖x‖)) (ball 0 1) := by
    haveI := freq_finite (m+1)
    exact Integrable.of_bound (μ:=freqVol (m+1)) (by apply Measurable.aestronglyMeasurable; fun_prop) 1 (Filter.Eventually.of_forall fun _ => b _)
  refine polar_slice ((integrable_indicator_iff measurableSet_ball).mpr h) _ ?_
  intro x
  have e : ‖x‖^2 < 1 ↔ ‖x‖ < 1 := by constructor <;> intro h1 <;> nlinarith [norm_nonneg x]
  simp [sectionValue,indicator,mem_ball,e,sqrt_sq (norm_nonneg x)]

end PlaneWave
