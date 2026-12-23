import ScalarBands

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


def expCut (x : ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, x^k / k.factorial

def envCut (y : ℝ) (n : ℕ) :=
  0.787*(2*expCut (0.39285*y) (n+2)-expCut (0.0714*y) (n+2)) +
  0.213*(expCut (0.28285*y) (n+2) + 16*0.4857/9*y*expCut (0.28285*y) (n+1)
    - 8*0.4857^2/9*y^2*expCut (0.28285*y) n)

theorem tail_dom (n : ℕ) (h : 25 ≤ n) :
    0.213*(8*0.4857^2/9)*(n+2:ℝ)*(n+1:ℝ)*0.28285^n ≤
      0.787*0.39285^(n+2) := by
  induction n,h using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have k : (25:ℝ) ≤ n := by exact_mod_cast h
    have q : ((n:ℝ)+3)*0.28285 ≤ ((n:ℝ)+1)*0.39285 := by linarith
    have p := mul_le_mul_of_nonneg_left q
      (show 0 ≤ 0.213*(8*0.4857^2/9)*(n+2:ℝ)*0.28285^n by positivity)
    push_cast
    rw [pow_succ (0.28285:ℝ) n,show n+1+2 = (n+2)+1 by omega,pow_succ (0.39285:ℝ)]
    linarith only [p,mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 0.39285 by norm_num)]

theorem env_step {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (h : 25 ≤ n) :
    envCut y n ≤ envCut y (n+1) := by
  let f := fun m : ℕ => (m.factorial : ℝ)
  have a : 0.213*(8*0.4857^2/9)*y^2*((0.28285*y)^n/f n) ≤
      0.787*((0.39285*y)^(n+2)/f (n+2)) := by
    have e : f (n+2) = ((n:ℝ)+2)*((n:ℝ)+1)*f n := by
      simp only [f,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
      ring
    have p : 0 < f n := by unfold f; positivity
    rw [e,mul_pow,mul_pow]
    conv_lhs => rw [← mul_div_assoc]
    conv_rhs => rw [← mul_div_assoc]
    rw [div_le_div_iff₀ p (by positivity)]
    have t := mul_le_mul_of_nonneg_right (tail_dom n h)
      (show 0 ≤ y^(n+2) * f n by positivity)
    rw [pow_add y] at t ⊢
    linarith only [t]
  have b : (0.0714*y)^(n+2)/f (n+2) ≤ (0.39285*y)^(n+2)/f (n+2) := by
    apply div_le_div_of_nonneg_right _ (by unfold f; positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have t (x : ℝ) (k : ℕ) : expCut x (k+1) = expCut x k + x^k/f k :=
    Finset.sum_range_succ _ _
  have c : 0 ≤ (0.28285*y)^(n+2)/f (n+2) := by unfold f; positivity
  have d : 0 ≤ y*((0.28285*y)^(n+1)/f (n+1)) := by unfold f; positivity
  unfold envCut
  conv_rhs =>
    rw [show n+1+2 = (n+2)+1 by omega,t _ (n+2),t _ (n+2),t _ (n+2)]
    rhs; rhs
    lhs; rhs; rhs; rw [t _ (n+1)]
  conv_rhs => rhs; rhs; rhs; rhs; rw [t _ n]
  linarith only [a,b,c,d]

theorem expCut_lim (x : ℝ) (j : ℕ) :
    Tendsto (fun n => expCut x (n+j)) atTop (𝓝 (exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat j)

theorem env_global {y : ℝ} (hy : 0 ≤ y) :
    envCut y 25 ≤ exp (0.39285*y) *
      Envelope.H 0.213 0.4857 0.11 0.10715 y := by
  have h := (((expCut_lim (0.39285*y) 2).const_mul 2).sub
    (expCut_lim (0.0714*y) 2)).const_mul 0.787
  have g := (((expCut_lim (0.28285*y) 2).add
    ((expCut_lim (0.28285*y) 1).const_mul (16*0.4857/9*y))).sub
    ((expCut_lim (0.28285*y) 0).const_mul (8*0.4857^2/9*y^2))).const_mul 0.213
  refine (ge_of_tendsto (h.add g) ?_).trans_eq ?_
  · filter_upwards [eventually_ge_atTop 25] with n hn
    change envCut y 25 ≤ envCut y n
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact ih.trans (env_step hy h)
  · have p : exp (0.39285*y) * exp (-3*0.10715*y) = exp (0.0714*y) :=
      by rw [← exp_add]; congr 1; ring
    have q : exp (0.39285*y) * exp (-0.11*y) = exp (0.28285*y) :=
      by rw [← exp_add]; congr 1; ring
    unfold Envelope.H
    rw [← p,← q]
    ring

end PlaneWave
