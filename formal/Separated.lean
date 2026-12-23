import GaussTail

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3000000

def rate4 (i : Fin 4) : ℝ := ![0, 93/100, 53/4, 1418/100] i
def gain4 (i : Fin 4) : ℝ := ![7/250, 1, -(7/250), -1] i

theorem rate_nonnegative (i : Fin 4) : 0 ≤ rate4 i := by
  fin_cases i <;> norm_num [rate4]

theorem weight_four (t : ℝ) :
    bandWeight t = ∑ i : Fin 4, gain4 i * exp (-rate4 i*t) := by
  rw [Fin.sum_univ_four]
  change bandWeight t = 7/250 * exp (-0*t) + 1*exp (-(93/100)*t) +
    (-(7/250))*exp (-(53/4)*t) + (-1)*exp (-(1418/100)*t)
  unfold bandWeight
  have e : exp (-(1418/100)*t) = exp (-(93/100)*t)*exp (-(53/4)*t) := by
    rw [← exp_add]; congr 1; ring
  rw [e,neg_zero,zero_mul,exp_zero]
  norm_num
  ring

def tailValue (x : ℝ) : ℕ → ℝ
  | 0 => √(π/2)*exp (x^2/2)*complementaryError (x/√2)
  | 1 => 1-x*tailValue x 0
  | n+2 => (n+1:ℝ)*tailValue x n - x*tailValue x (n+1)

theorem tail_value {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : tailMoment k x = tailValue x k := by
  induction k using Nat.twoStepInduction with
  | zero => exact tail_zero x
  | one => rw [tail_recurrence 0 hx,tailValue,tail_zero]; simp [tailValue]
  | more k a b =>
    rw [tail_recurrence (k+1) hx,tailValue,Nat.add_sub_cancel,a,b,
      zero_pow (by omega : k+1 ≠ 0),zero_add,Nat.cast_add_one]

def gammaTerm (j : ℕ) (r t : ℝ) := t^j * exp (-(r*t))

theorem gamma_term {r : ℝ} (hr : 0 < r) (j : ℕ) :
    IntegrableOn (gammaTerm j r) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), gammaTerm j r t) = j.factorial / r^(j+1) := by
  constructor
  · have i := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(j:ℝ)) (p:=1) (b:=r)
      (by linarith [Nat.cast_nonneg (α:=ℝ) j]) le_rfl hr
    simpa only [gammaTerm,rpow_natCast,rpow_one,neg_mul] using i
  have a := integral_rpow_mul_exp_neg_mul_Ioi (a:=(j:ℝ)+1) (by positivity) hr
  rw [add_sub_cancel_right,Gamma_nat_eq_factorial,← Nat.cast_add_one,rpow_natCast,
    div_pow,one_pow,one_div,inv_mul_eq_div] at a
  simpa only [gammaTerm,rpow_natCast] using a
end PlaneWave
