import OpenSet

noncomputable section
namespace PlaneWave
open MeasureTheory Real Filter
variable {d : ℕ}
set_option maxHeartbeats 1500000

def blur (p : Measure (E d)) (f : E d → ℝ) (x : E d) := ∫ z, f (x+z) ∂p
def corr (f g : E d → ℝ) (h : E d) := ∫ x, f x * g (x+h)

structure Profile (f : E d → ℝ) : Prop where
  meas : Measurable f
  integ : Integrable f
  range : ∀ x, f x ∈ Set.Icc (0:ℝ) 1

variable {f g : E d → ℝ} (p : Measure (E d)) [IsProbabilityMeasure p]

theorem indicator_profile {Ω : Set (E d)} (m : MeasurableSet Ω) (fin : volume Ω ≠ ⊤) :
    Profile (Ω.indicator 1) := by
  refine ⟨measurable_const.indicator m, (integrable_indicator_iff m).mpr
    (integrableOn_const fin), fun x => ?_⟩
  by_cases h : x ∈ Ω <;> simp [h]

theorem blur_mass (a : Profile f) :
    Profile (blur p f) ∧ (∫ x, blur p f x) = ∫ x, f x := by
  have m : Measurable (Function.uncurry fun x z => f (x+z)) :=
    a.meas.comp (measurable_fst.add measurable_snd)
  have i : Integrable (Function.uncurry fun x z => f (x+z)) (volume.prod p) := by
    rw [integrable_prod_iff' m.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z =>
      ((measurePreserving_add_right volume z).integrable_comp a.integ.1).mpr a.integ, ?_⟩
    simp only [Function.uncurry,integral_add_right_eq_self (fun x => ‖f x‖)]
    exact integrable_const _
  refine ⟨⟨m.stronglyMeasurable.integral_prod_right.measurable,
    i.integral_prod_left, fun x => ?_⟩, ?_⟩
  · have j : Integrable (fun z => f (x+z)) p := by
      apply Integrable.of_bound (a.meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
      exact Eventually.of_forall fun z => by
        change ‖f (x+z)‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (a.range _).1]; exact (a.range _).2
    refine ⟨integral_nonneg (fun z => (a.range _).1), ?_⟩
    simpa using integral_mono j (integrable_const (1:ℝ)) (fun z => (a.range _).2)
  · unfold blur
    rw [integral_integral_swap i]
    simp [integral_add_right_eq_self]

theorem corr_reverse (f g : E d → ℝ) (h : E d) : corr f g h = corr g f (-h) := by
  unfold corr
  rw [← integral_add_right_eq_self (fun x => g x * f (x + -h)) h]
  simp [mul_comm]

theorem corr_blur (a : Profile f) (b : Profile g) (h : E d) :
    corr f (blur p g) h = ∫ z, corr f g (h+z) ∂p := by
  have i : Integrable (Function.uncurry fun x z => f x * g (x+(h+z))) (volume.prod p) := by
    have k := a.integ.mul_prod (integrable_const (μ:=p) (1:ℝ))
    refine k.mono (((a.meas.comp measurable_fst).mul
      (b.meas.comp (measurable_fst.add (measurable_const.add measurable_snd)))).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨x,z⟩ => ?_)
    simp only [Function.uncurry,norm_mul,mul_one]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (b.range _).1]
    exact (b.range _).2
  unfold corr blur
  simp_rw [add_assoc, ← integral_const_mul]
  exact integral_integral_swap i

theorem corr_pair (a : Profile f) (b : Profile g) (v w : E d) :
    Integrable (fun x => f (x+v) * g (x+w)) ∧
    (∫ x, f (x+v) * g (x+w)) = corr f g (w-v) := by
  have i := ((measurePreserving_add_right volume v).integrable_comp a.integ.1).mpr a.integ
  have j := ((measurePreserving_add_right volume w).integrable_comp b.integ.1).mpr b.integ
  refine ⟨i.mono (i.1.mul j.1) (Eventually.of_forall fun x => ?_), ?_⟩
  · rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (b.range _).1]
    exact (b.range _).2
  · unfold corr
    rw [← integral_add_right_eq_self (fun x => f x * g (x + (w-v))) v]
    simp [add_assoc,add_comm v]
end PlaneWave
