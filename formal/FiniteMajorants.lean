import CapAffine
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 2500000

def sqrtTop (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => sqrtTop h n + (1-h^2-(sqrtTop h n)^2)/2

theorem sqrt_top {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) (n : ℕ) :
    √(1-h^2) ≤ sqrtTop h n ∧ sqrtTop h n ≤ 1 := by
  have b := Real.sq_sqrt (show 0 ≤ 1-h^2 by nlinarith)
  have a : √(1-h^2) ≤ 1 := by nlinarith [sq_nonneg h]
  induction n with
  | zero => exact ⟨a,le_rfl⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := ih
    rw [sqrtTop]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ 2-sqrtTop h n-√(1-h^2) by linarith)]
    · nlinarith [sq_nonneg (sqrtTop h n-1),sq_nonneg h]

def sinTop (m : ℕ) (h : ℝ) :=
  (1-h^2)^(m/2) * (if m%2 = 0 then 1 else sqrtTop h 6)

theorem sin_top {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) (m : ℕ) :
    (√(1-h^2))^m ≤ sinTop m h := by
  have a : 0 ≤ 1-h^2 := by nlinarith
  conv => lhs; rw [← Nat.mod_add_div m 2,pow_add,pow_mul,sq_sqrt a,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a _)
  split
  · rename_i e; rw [e,pow_zero]
  · rw [show m%2=1 by omega,pow_one]; exact (sqrt_top lo hi 6).1

def wallisFloor : ℕ → ℝ
  | 0 => 3.1415926/2
  | 1 => 1
  | n+2 => (n+1:ℝ)*wallisFloor n/(n+2:ℝ)

theorem wallis_floor (n : ℕ) : 0 < wallisFloor n ∧ wallisFloor n ≤ sineCap 0 n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [wallisFloor,sineCap,arccos_zero]
    constructor
    · norm_num
    · linarith [pi_gt_d20]
  | one => norm_num [wallisFloor,sineCap]
  | more n ih _ =>
    rw [wallisFloor,sineCap,zero_mul,sub_zero]
    have p := ih.1
    exact ⟨by positivity, div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ih.2 (by positivity)) (by positivity)⟩

def finiteFloor (d : ℕ) (y : ℝ) :=
  5000/3617 * ((1-mix d) * (2*truncExp 75 (tau d*y)-truncExp 88 (4*tau d*y)) +
    mix d * ((1+16*beta d*y/9)*truncExp 75 ((tau d+delta d)*y) -
      (8*(beta d)^2*y^2/9)*truncExp 76 ((tau d+delta d)*y)))

theorem finite_floor (d : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    finiteFloor d y ≤ comparison d y := by
  have t : 0 ≤ tau d := by unfold tau; split_ifs <;> positivity
  have b : 0 ≤ beta d := by unfold beta; split_ifs <;> positivity
  have v : 0 ≤ delta d := by unfold delta; split_ifs <;> positivity
  have a : 0 ≤ mix d := by unfold mix; split_ifs <;> positivity
  have c : 0 ≤ 1-mix d := by unfold mix; split_ifs <;> norm_num
  have L := sub_le_sub (mul_le_mul_of_nonneg_left (trunc_odd 37 (mul_nonneg t hy))
    (by norm_num : (0:ℝ) ≤ 2)) (trunc_even 44 (show 0 ≤ 4*tau d*y by positivity))
  have f := mul_nonneg (add_nonneg t v) hy
  have R := sub_le_sub (mul_le_mul_of_nonneg_left (trunc_odd 37 f)
    (by positivity : 0 ≤ 1+16*beta d*y/9)) (mul_le_mul_of_nonneg_left (trunc_even 38 f)
    (by positivity : 0 ≤ 8*(beta d)^2*y^2/9))
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 5000/3617)
  refine (add_le_add (mul_le_mul_of_nonneg_left L c) (mul_le_mul_of_nonneg_left R a)).trans_eq ?_
  unfold Envelope.H
  rw [show -(4*tau d*y) = -tau d*y + -3*tau d*y by ring,
    show -((tau d+delta d)*y) = -tau d*y + -delta d*y by ring,
    exp_add,exp_add,neg_mul (tau d)]
  ring

end PlaneWave
