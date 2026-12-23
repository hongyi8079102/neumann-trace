import Base
noncomputable section
namespace SP24
open MeasureTheory
set_option maxHeartbeats 1200000

variable {X : Type*} [MeasurableSpace X]
def overlap (μ : Measure X) (f : X → ℝ) (τ : X → X) :=
  (∫ x, f x * f (τ x) ∂μ) / (∫ x, f x ∂μ)

theorem shared_upper {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (hb : ∀ x, f x = 0 ∨ f x = 1) (hm : 0 < ∫ x, f x ∂μ)
    {τ : X → X} (ht : MeasurePreserving τ μ μ) (he : MeasurableEmbedding τ) :
    2*overlap μ f τ - overlap μ f (τ ∘ τ) ≤ 1 := by
  have hh (t : X → X) (h : MeasurePreserving t μ μ) :
      Integrable (fun x => f x * f (t x)) μ := by
    have a := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
    apply hf.mono (hf.aestronglyMeasurable.mul a.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => by
      rcases hb (t x) with h|h <;> simp [h])
  have a := hh τ ht
  have b := hh (τ ∘ τ) (ht.comp ht)
  have c := (ht.integrable_comp a.aestronglyMeasurable).mpr a
  have e := (ht.integrable_comp hf.aestronglyMeasurable).mpr hf
  have h := integral_mono (a.add c) (e.add b) (fun x => by
    simp only [Pi.add_apply, Function.comp_apply]
    rcases hb x with h₀|h₀ <;> rcases hb (τ x) with h₁|h₁ <;>
      rcases hb (τ (τ x)) with h₂|h₂ <;> norm_num [h₀,h₁,h₂])
  simp only [Pi.add_apply] at h
  have ea : (∫ x, ((fun z => f z * f (τ z)) ∘ τ) x ∂μ) =
      (∫ x, f x * f (τ x) ∂μ) := ht.integral_comp he (fun z => f z * f (τ z))
  have eb : (∫ x, (f ∘ τ) x ∂μ) = (∫ x, f x ∂μ) := ht.integral_comp he f
  rw [integral_add a c,integral_add e b,ea,eb] at h
  unfold overlap
  rw [← mul_div_assoc, ← sub_div, div_le_iff₀ hm]
  simp only [Function.comp_apply, one_mul] at h ⊢
  linarith only [h]

theorem average_bound {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (hb : ∀ x, f x = 0 ∨ f x = 1) (hm : 0 < ∫ x, f x ∂μ)
    (τ : Z → X → X) (ht : ∀ z, MeasurePreserving (τ z) μ μ)
    (he : ∀ z, MeasurableEmbedding (τ z)) :
    (∫ z, 2*overlap μ f (τ z) - overlap μ f (τ z ∘ τ z) ∂ν) ≤ 1 := by
  by_cases hi : Integrable (fun z => 2*overlap μ f (τ z) - overlap μ f (τ z ∘ τ z)) ν
  · have h := integral_mono hi (integrable_const (1:ℝ)) (fun z => shared_upper hf hb hm (ht z) (he z))
    simpa using h
  · rw [integral_undef hi]; norm_num
end SP24
