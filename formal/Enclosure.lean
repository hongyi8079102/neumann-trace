import ScaledLens
import Shell

noncomputable section
namespace PlaneWave
open MeasureTheory Real Metric Filter Set
set_option maxHeartbeats 2500000
variable {d : ℕ}

theorem mid_nonneg (h x : E d) : 0 ≤ midKernel h x :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (window_nonneg _ _)) (window_nonneg _ _)

theorem mid_active {h x : E d} (e : midKernel h x ≠ 0) :
    0 < level (x+h) ∧ 0 < level (x-h) ∧ 0 < midDepth h x := by
  have a : 0 < level (x+h) := by
    by_contra k
    exact e (by simp [midKernel,unitWeight,window,k])
  have b : 0 < level (x-h) := by
    by_contra k
    exact e (by simp [midKernel,unitWeight,window,k])
  exact ⟨a,b,by linarith [(levels h x).1,(levels h x).2]⟩

def innerRadius (h : E d) := √(1 - midY h / d)

theorem inner_radius (h : E d) (hy : midY h < d) :
    0 < innerRadius h ∧ (innerRadius h)^2 = 1 - midY h / d ∧
    (innerRadius h)^2 ≤ 1 ∧ (innerRadius h)^d ≤ exp (-(midY h)/2) := by
  have y : 0 ≤ midY h := by unfold midY; positivity
  have j : 0 < (d:ℝ) := y.trans_lt hy
  have k : 0 < 1-midY h/d := sub_pos.mpr ((div_lt_one j).mpr hy)
  have e : (innerRadius h)^2 = 1-midY h/d := sq_sqrt k.le
  refine ⟨sqrt_pos.mpr k,e,e.trans_le (sub_le_self _ (by positivity)),?_⟩
  have r : innerRadius h ≤ exp (-midY h/(2*d)) := by
    have a := add_one_le_exp (-midY h/d)
    have b : exp (-midY h/(2*d))^2 = exp (-midY h/d) := by
      rw [sq,← exp_add]; congr 1; ring
    rw [← b,neg_div] at a
    exact (sq_le_sq₀ (show 0 ≤ innerRadius h from sqrt_nonneg _) (exp_pos _).le).mp (by linarith only [e,a])
  have u := pow_le_pow_left₀ (sqrt_nonneg _) r d
  rwa [← exp_nat_mul,show (d:ℝ)*(-midY h/(2*d)) = -midY h/2 by field_simp; ring] at u

def majorant (h x : E d) := (ball (0:E d) 1).indicator
  (fun z => 3*((1+midY h)^2+(level z)^2)) x

theorem kernel_majorant (hd : 42 ≤ d) {h : E d} (hy : midY h < d) (x : E d) :
    midKernel h (innerRadius h • x) ≤ majorant h x := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨hr,er,r,_⟩ := inner_radius h hy
  have e : midDepth h (innerRadius h • x) = (innerRadius h)^2*level x := by
    have a := dim_pos d
    unfold midDepth level
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,er]
    field_simp
    ring
  by_cases k : midKernel h (innerRadius h • x) = 0
  · rw [k]
    exact indicator_nonneg (fun _ _ => by positivity) _
  have p := (mid_active k).2.2
  have l : 0 < level x := (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp (e ▸ p)
  have hx : x ∈ ball (0:E d) 1 := by simpa [mem_ball] using (level_pos x).mp l
  have a := high_offset hd
  have y : 0 ≤ midY h := by unfold midY; positivity
  have b : (offset d + midY h + midDepth h (innerRadius h • x))^2 ≤ (1+midY h+level x)^2 :=
    pow_le_pow_left₀ (by linarith [a.1]) (by nlinarith [a.2]) 2
  unfold majorant midKernel
  rw [indicator_of_mem hx]
  have j (z : E d) : unitWeight z ≤ 11/10 := window_bound hd _
  refine (mul_le_mul (mul_le_mul b (j _) (window_nonneg _ _) (sq_nonneg _))
    (j _) (window_nonneg _ _) (by positivity)).trans ?_
  nlinarith only [sq_nonneg (1+midY h-level x),sq_nonneg (1+midY h),sq_nonneg (level x)]

theorem majorant_integral [NeZero d] (h : E d) :
    Integrable (majorant h) ∧ (∫ x, majorant h x) ≤ 3*(midY h+2)^2*ballVol d := by
  have k : IntegrableOn (fun z : E d => (level z)^2) (ball 0 1) :=
    ((show Continuous (fun z : E d => (level z)^2) by unfold level; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have i : IntegrableOn (fun _ : E d => (1+midY h)^2) (ball 0 1) :=
    integrableOn_const measure_ball_ne_top
  unfold majorant
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr ((i.add k).const_mul 3),?_⟩
  rw [integral_indicator measurableSet_ball,integral_const_mul,integral_add i k,setIntegral_const,
    smul_eq_mul]
  have p := ball_positive d
  have y : 0 ≤ midY h := by unfold midY; positivity
  change 3 * (ballVol d * _ + _) ≤ _
  linarith only [second_shell d,mul_nonneg y p.le,p]

theorem mid_bound (hd : 42 ≤ d) {h : E d} (hy : midY h < d) :
    midIntegral h ≤ 3*(midY h+2)^2*ballVol d * exp (-midY h/2) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨hr,_,_,r⟩ := inner_radius h hy
  obtain ⟨i,k⟩ := majorant_integral h
  unfold midIntegral
  rw [dilation _ hr 0,mul_comm]
  simp only [add_zero]
  exact mul_le_mul ((integral_mono_of_nonneg (Eventually.of_forall fun _ => mid_nonneg _ _)
    i (Eventually.of_forall (kernel_majorant hd hy))).trans k) r (by positivity)
    (by have := ball_positive d; positivity)
end PlaneWave
