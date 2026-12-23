import Spline
import Steps

noncomputable section
namespace PlaneWave
open Heat MeasureTheory Set Filter Topology
set_option maxHeartbeats 1800000

def inward (x t : ℝ) := (1-t)*x+t/2

theorem inward_limit (x : ℝ) : Tendsto (inward x) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous (inward x) := by unfold inward; fun_prop
  simpa [inward] using (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto

theorem edge_limit {x y : ℝ} (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) :
    Tendsto (fun t => edge (inward x t) (inward y t)) (𝓝[>] 0) (𝓝 (edge x y)) := by
  by_cases e : x = y
  · subst y
    simp [edge]
  have p : 0 < D ((x+y)/2) := by
    unfold D
    exact mul_pos (by rcases lt_or_gt_of_ne e with h|h <;> linarith [a.1,b.1])
      (by rcases lt_or_gt_of_ne e with h|h <;> linarith [a.2,b.2])
  have m := ((inward_limit x).add (inward_limit y)).div_const 2
  exact (((tendsto_const_nhds.sub (m.const_mul 2)).div
    (m.mul (tendsto_const_nhds.sub m)) p.ne').const_mul (4/9)).mul
      (((inward_limit y).sub (inward_limit x)).pow 3)

theorem spline_closed {l u r : ℝ} (a : l ∈ Icc (0:ℝ) 1) (b : u ∈ Icc (0:ℝ) 1)
    (c : r ∈ Icc (0:ℝ) 1) :
    cost l u r ≤ (r+l-2*u)^2 - edge u r + edge l u := by
  by_cases e : l = u ∧ u = r
  · rcases e with ⟨rfl,rfl⟩
    simp [cost,edge]
    exact sq_nonneg _
  have p : 0 < D (center l u r) := by
    unfold D center
    have h := a.1; have i := b.1; have j := c.1
    have k := a.2; have m := b.2; have n := c.2
    apply mul_pos
    · by_contra! z; exact e ⟨by linarith, by linarith⟩
    · by_contra! z; exact e ⟨by linarith, by linarith⟩
  have m := (((inward_limit l).add ((inward_limit u).const_mul 4)).add (inward_limit r)).div_const 6
  have left : Tendsto (fun t => cost (inward l t) (inward u t) (inward r t))
      (𝓝[>] 0) (𝓝 (cost l u r)) :=
    (((((inward_limit r).sub (inward_limit l)).div_const 2).pow 4).div
      (m.mul (tendsto_const_nhds.sub m)) p.ne').const_mul _
  have right := (((((inward_limit r).add (inward_limit l)).sub
    ((inward_limit u).const_mul 2)).pow 2).sub (edge_limit b c)).add (edge_limit a b)
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht h
  have g {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : inward x t ∈ Ioo (0:ℝ) 1 := by
    have u : 0 < t := ht
    have v : t < 1 := h
    unfold inward
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  exact spline_entropy (g a) (g b) (g c)

theorem edge_bound {x y : ℝ} (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) :
    ‖edge x y‖ ≤ 2*(x+y) := by
  by_cases e : x = y
  · subst y; simp [edge]; linarith [a.1]
  have p : 0 < D ((x+y)/2) := by
    unfold D
    exact mul_pos (by rcases lt_or_gt_of_ne e with h|h <;> linarith [a.1,b.1])
      (by rcases lt_or_gt_of_ne e with h|h <;> linarith [a.2,b.2])
  have h : |1-2*((x+y)/2)| ≤ 1 := abs_le.mpr ⟨by linarith [a.2,b.2],by linarith [a.1,b.1]⟩
  have i : |y-x| ≤ x+y := abs_le.mpr ⟨by linarith [b.1], by linarith [a.1]⟩
  have j : |y-x|^2 ≤ 4*D ((x+y)/2) := by
    rw [sq_abs]; unfold D
    nlinarith [a.1,a.2,b.1,b.2]
  unfold edge phi
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_div (1-2*((x+y)/2)) (D ((x+y)/2)),abs_of_pos p,abs_pow,
    abs_of_pos (show (0:ℝ)<4/9 by norm_num),← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ p,
    pow_succ]
  have k := mul_le_mul j i (abs_nonneg _) (by positivity)
  have q := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |y-x|^2*|y-x|)
  nlinarith only [k,q, mul_nonneg p.le (add_nonneg a.1 b.1)]

variable {d : ℕ} {f : E d → ℝ}

def entropyEnergy (f : E d → ℝ) (h : E d) :=
  ∫ x, cost (f (x-h)) (f x) (f (x+h))

theorem spline_bound (p : Profile f) (h : E d) :
    Integrable (fun x => cost (f (x-h)) (f x) (f (x+h))) ∧
    entropyEnergy f h ≤ secondEnergy f h := by
  have m := p.meas
  have j : Integrable (fun x => f (x+h)) :=
    ((measurePreserving_add_right volume h).integrable_comp p.integ.1).mpr p.integ
  let F := fun x => edge (f x) (f (x+h))
  have i : Integrable F := by
    refine ((p.integ.add j).const_mul 2).mono' (by unfold F edge phi D; fun_prop)
      (Eventually.of_forall fun x => edge_bound (p.range x) (p.range (x+h)))
  have k := ((measurePreserving_add_right volume (-h)).integrable_comp i.1).mpr i
  have l : Integrable (fun x => (f (x+h)+f (x-h)-2*f x)^2) := by
    have a := (step_pair p 0 h).1
    have b := (step_pair p 0 (-h)).1
    have c := (step_pair p (-h) h).1
    simp only [add_zero,← sub_eq_add_neg] at a b c
    refine (((a.const_mul 2).add (b.const_mul 2)).sub c).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  have r (x : E d) : cost (f (x-h)) (f x) (f (x+h)) ≤
      (f (x+h)+f (x-h)-2*f x)^2 - F x + F (x + -h) := by
    simpa [F,sub_eq_add_neg] using spline_closed (p.range (x-h)) (p.range x) (p.range (x+h))
  have s : Integrable (fun x => cost (f (x-h)) (f x) (f (x+h))) := by
    refine ((l.sub i).add k).mono' (by apply Measurable.aestronglyMeasurable; unfold cost D center; fun_prop)
      (Eventually.of_forall fun x => ?_)
    have a := p.range (x-h)
    have b := p.range x
    have c := p.range (x+h)
    have e : 0 ≤ D (center (f (x-h)) (f x) (f (x+h))) := by
      unfold D center
      exact mul_nonneg (by linarith [a.1,b.1,c.1]) (by linarith [a.2,b.2,c.2])
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold cost; positivity)]
    exact r x
  refine ⟨s,?_⟩
  have q := integral_mono s ((l.sub i).add k) r
  simp only [Pi.add_apply] at q
  rw [integral_add (l.sub i) k] at q
  simp only [Pi.sub_apply,Function.comp_apply] at q
  rw [integral_sub l i,integral_add_right_eq_self,sub_add_cancel] at q
  exact q
end PlaneWave
