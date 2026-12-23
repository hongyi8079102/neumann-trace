import Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Derivative of exp(x) times its truncated reciprocal. No smallness
assumption on x is used in the two one-sided Taylor inequalities. -/
noncomputable section
namespace PlaneWave
open Real Set
set_option maxHeartbeats 1500000

def truncExp (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (n+1), (-x)^j / j.factorial

theorem trunc_zero (n : ℕ) : truncExp n 0 = 1 := by
  induction n with
  | zero => simp [truncExp]
  | succ n ih =>
    unfold truncExp at *
    rw [Finset.sum_range_succ,ih]
    simp

theorem trunc_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => exp t * truncExp n t) (exp x * ((-x)^n/n.factorial)) x := by
  induction n with
  | zero => simpa [truncExp] using hasDerivAt_exp x
  | succ n ih =>
    have h := (hasDerivAt_exp x).fun_mul
      ((((hasDerivAt_id' x).neg).fun_pow (n+1)).div_const ((n+1).factorial:ℝ))
    have e (t : ℝ) : exp t * truncExp (n+1) t =
        exp t * truncExp n t + exp t * ((-t)^(n+1)/(n+1).factorial) := by
      unfold truncExp
      rw [Finset.sum_range_succ,mul_add]
    simp_rw [e]
    convert ih.add h using 1
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have hp : 0 < (n.factorial:ℝ) := by positivity
    field_simp
    ring

theorem trunc_even (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ truncExp (2*n) x := by
  have d := trunc_deriv (2*n)
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) (fun t _ =>
      mul_nonneg (exp_pos _).le (div_nonneg ((even_two_mul n).pow_nonneg _) (by positivity)))
  have p := m (left_mem_Ici) (mem_Ici.mpr hx) hx
  dsimp only at p
  rw [trunc_zero,exp_zero,one_mul] at p
  rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
  exact p

theorem trunc_odd (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : truncExp (2*n+1) x ≤ exp (-x) := by
  have d := trunc_deriv (2*n+1)
  have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) (fun t ht => by
      have k : 0 ≤ t := interior_subset ht
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos ((even_two_mul n).pow_nonneg _) (neg_nonpos.mpr k))
  have p := m left_mem_Ici (mem_Ici.mpr hx) hx
  dsimp only at p
  rw [trunc_zero,exp_zero,one_mul] at p
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact p
end PlaneWave
