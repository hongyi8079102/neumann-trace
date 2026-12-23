import Smooth

noncomputable section
namespace PlaneWave
open MeasureTheory Real Filter
variable {d : ℕ} {f : E d → ℝ}
set_option maxHeartbeats 1400000

def firstEnergy (f : E d → ℝ) (h : E d) := ∫ x, (f (x+h)-f x)^2
def secondEnergy (f : E d → ℝ) (h : E d) := ∫ x, (f (x+h)+f (x-h)-2*f x)^2

theorem step_pair (p : Profile f) (v w : E d) :
    Integrable (fun x => (f (x+w)-f (x+v))^2) ∧
    (∫ x, (f (x+w)-f (x+v))^2) = 2*(corr f f 0 - corr f f (w-v)) := by
  obtain ⟨i,b⟩ := corr_pair p p v v
  obtain ⟨j,c⟩ := corr_pair p p w w
  obtain ⟨k,e⟩ := corr_pair p p v w
  have r (x : E d) : (f (x+w)-f (x+v))^2 =
      f (x+v)*f (x+v) + f (x+w)*f (x+w) - 2*(f (x+v)*f (x+w)) := by ring
  simp_rw [r]
  exact ⟨(i.add j).sub (k.const_mul 2), by
    erw [integral_sub (i.add j) (k.const_mul 2), integral_add i j,integral_const_mul,b,c,e,
      sub_self,sub_self]; ring⟩

theorem step_first (p : Profile f) (h : E d) :
    firstEnergy f h = 2*(corr f f 0 - corr f f h) := by
  simpa [firstEnergy] using (step_pair p 0 h).2

theorem step_second (p : Profile f) (h : E d) :
    secondEnergy f h = 4 * firstEnergy f h - firstEnergy f ((2:ℝ) • h) := by
  obtain ⟨i,b⟩ := step_pair p 0 h
  obtain ⟨j,c⟩ := step_pair p 0 (-h)
  obtain ⟨k,e⟩ := step_pair p (-h) h
  simp only [sub_neg_eq_add, sub_zero, add_zero, ← sub_eq_add_neg] at i j k b c e
  have r (x : E d) : (f (x+h)+f (x-h)-2*f x)^2 =
      2*(f (x+h)-f x)^2 + 2*(f (x-h)-f x)^2 - (f (x+h)-f (x-h))^2 := by ring
  unfold secondEnergy
  simp_rw [r]
  erw [integral_sub ((i.const_mul 2).add (j.const_mul 2)) k,
    integral_add (i.const_mul 2) (j.const_mul 2),integral_const_mul,integral_const_mul,b,c,e,
    ← corr_reverse f f h, step_first p,step_first p,two_smul]
  ring

theorem corr_integrable (p : Profile f) (μ : Measure (E d)) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun z => corr f f (t • z)) μ := by
  have i : Integrable (Function.uncurry fun z x => f x * f (x+t • z)) (μ.prod volume) := by
    have k := (integrable_const (μ:=μ) (1:ℝ)).mul_prod p.integ
    refine k.mono (((p.meas.comp measurable_snd).mul
      (p.meas.comp (measurable_snd.add (measurable_const.smul measurable_fst)))).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨z,x⟩ => ?_)
    simp only [Function.uncurry,one_mul,norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (p.range _).1]
    exact (p.range _).2
  exact i.integral_prod_left
end PlaneWave
