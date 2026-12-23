import FieldKernel
noncomputable section
namespace Mosaic
open PlaneWave MeasureTheory Set
open scoped Classical
variable {Ω A : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1400000

theorem finite_push [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : Ω → A} (hf : Measurable f) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ w : A → ℝ, Law w ∧ ∀ g : A → ℝ, ∑ a, w a * g a = ∫ x, g (f x) ∂μ := by
  let w := fun a => (μ.map f).real {a}
  have e (g : A → ℝ) : ∑ a, w a * g a = ∫ x, g (f x) ∂μ := by
    rw [← integral_map hf.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
      integral_fintype g Integrable.of_finite]
    rfl
  refine ⟨w,⟨fun _ => measureReal_nonneg,?_⟩,e⟩
  simpa using e (fun _ => 1)

theorem binary_push {I : Type} [Fintype I] {S : I → Set Ω}
    (m : ∀ i, MeasurableSet (S i)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ w : (I → Bool) → ℝ, Law w ∧
      (∀ i, ∑ a, w a * (if a i = true then 1 else 0) = ∫ x, (S i).indicator (1 : Ω → ℝ) x ∂μ) ∧
      ∀ i j, ∑ a, w a * ((if a i = true then 1 else 0) * (if a j = true then 1 else 0)) =
        ∫ x, (S i).indicator (1 : Ω → ℝ) x * (S j).indicator (1 : Ω → ℝ) x ∂μ := by
  let f (x : Ω) (i : I) := if x ∈ S i then true else false
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    Measurable.ite (m i) measurable_const measurable_const
  obtain ⟨w,h,e⟩ := finite_push hf μ
  have k (x : Ω) (i : I) :
      (if f x i = true then (1:ℝ) else 0) = (S i).indicator (1 : Ω → ℝ) x := by
    by_cases b : x ∈ S i <;> simp [f,b]
  refine ⟨w,h,fun i => ?_,fun i j => ?_⟩
  · simpa only [k] using e (fun a => if a i = true then 1 else 0)
  · simpa only [k] using e (fun a =>
      (if a i = true then 1 else 0) * (if a j = true then 1 else 0))

end Mosaic
