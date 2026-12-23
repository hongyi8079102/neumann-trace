import Edges

noncomputable section
namespace PlaneWave
open MeasureTheory Heat Filter
variable {d : ℕ} {f : E d → ℝ}
set_option maxHeartbeats 2400000

def spread (l u r : ℝ) := (D l + 4*D u + D r + (l-u)^2 + (r-u)^2)/6
def deficitMass (f : E d → ℝ) := ∫ x, D (f x)
def residual (b t l u r : ℝ) :=
  9/8/t^4*cost l u r - 6*b/(4*t^2)*(r-l)^2 + 9*b^2*spread l u r
def integrated (f : E d → ℝ) (b t : ℝ) (h : E d) :=
  9/8/t^4*secondEnergy f h - 6*b/(4*t^2)*firstEnergy f ((2:ℝ) • h) +
    9*b^2*(deficitMass f + firstEnergy f h / 3)

theorem residual_pos {l u r : ℝ} (a : l ∈ Set.Icc (0:ℝ) 1) (c : u ∈ Set.Icc (0:ℝ) 1)
    (e : r ∈ Set.Icc (0:ℝ) 1) (b t : ℝ) : 0 ≤ residual b t l u r := by
  by_cases z : l = u ∧ u = r
  · rcases z with ⟨rfl,rfl⟩
    have h : 0 ≤ D l := mul_nonneg a.1 (sub_nonneg.mpr a.2)
    simp only [residual,cost,spread,sub_self,zero_div,zero_pow (by decide : (4:ℕ) ≠ 0),
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    positivity
  have p : 0 < D (center l u r) := by
    unfold D center
    have h := a.1; have i := c.1; have j := e.1
    have k := a.2; have m := c.2; have n := e.2
    apply mul_pos
    · by_contra! x; exact z ⟨by linarith, by linarith⟩
    · by_contra! x; exact z ⟨by linarith, by linarith⟩
  have q : D (center l u r) ≤ spread l u r := by
    unfold spread D center
    nlinarith only [sq_nonneg (r+l-2*u)]
  have eq : residual b t l u r =
      (((r-l)/(2*t))^2-3*b*D (center l u r))^2 / D (center l u r) +
        9*b^2*(spread l u r-D (center l u r)) := by
    unfold residual cost
    by_cases ht : t = 0
    · subst t; norm_num; field_simp; ring
    field_simp
    ring
  rw [eq]
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr q))

theorem deficit_integrable (p : Profile f) : Integrable (fun x => D (f x)) := by
  have h := (corr_pair p p 0 0).1
  simp only [add_zero] at h
  simp_rw [show ∀ x, D x = x-x*x from fun x => by unfold D; ring]
  exact p.integ.sub h

theorem spread_integral (p : Profile f) (h : E d) :
    Integrable (fun x => spread (f (x-h)) (f x) (f (x+h))) ∧
    (∫ x, spread (f (x-h)) (f x) (f (x+h))) = deficitMass f + firstEnergy f h / 3 := by
  have i := deficit_integrable p
  have j (v : E d) : Integrable (fun x => D (f (x+v))) :=
    ((measurePreserving_add_right volume v).integrable_comp i.1).mpr i
  obtain ⟨k,a⟩ := step_pair p 0 (-h)
  obtain ⟨l,c⟩ := step_pair p 0 h
  simp only [add_zero,sub_zero] at k a l c
  simp only [spread,sub_eq_add_neg]
  have q := (j (-h)).add (i.const_mul 4)
  exact ⟨(((q.add (j h)).add k).add l).div_const 6, by
    rw [integral_div]
    erw [integral_add ((q.add (j h)).add k) l]
    simp only [Pi.add_apply]
    erw [integral_add (q.add (j h)) k]
    simp only [Pi.add_apply]
    erw [integral_add q (j h)]
    simp only [Pi.add_apply]
    rw [integral_add (j (-h)) (i.const_mul 4),integral_const_mul,a,c,← corr_reverse f f h,
      integral_add_right_eq_self (fun x => D (f x)) (-h),
      integral_add_right_eq_self (fun x => D (f x)) h,step_first p]
    unfold deficitMass; ring⟩

theorem local_upper (p : Profile f) (b t : ℝ) (h : E d) :
    let F := fun x => residual b t (f (x-h)) (f x) (f (x+h))
    Integrable F ∧ (∫ x, F x) ≤ integrated f b t h := by
  obtain ⟨i,a⟩ := spline_bound p h
  obtain ⟨j,c⟩ := step_pair p (-h) h
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at j c
  obtain ⟨k,e⟩ := spread_integral p h
  have m := (i.const_mul (9/8/t^4)).sub (j.const_mul (6*b/(4*t^2)))
  refine ⟨m.add (k.const_mul _),?_⟩
  dsimp only [residual,integrated]
  erw [integral_add m (k.const_mul (9*b^2))]
  simp only [Pi.sub_apply]
  rw [integral_sub (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,e,c,step_first p ((2:ℝ) • h),two_smul]
  exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left a (by positivity)) le_rfl) le_rfl
end PlaneWave
