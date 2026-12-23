import PackedProof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Set
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def readPoly : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, p, s => (p%base:ℕ) + s * readPoly n (p/base) s

theorem read_zero (n : ℕ) (s : ℝ) : readPoly n 0 s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [readPoly,ih]

theorem read_sound {p m : ℕ} {s r : ℝ} (h : D s p m r) (l : m < base)
    {n : ℕ} (b : p < base^n) : readPoly n p s = r := by
  have bp : 0 < base := by decide +kernel
  induction h generalizing n with
  | nil => exact read_zero n s
  | @cons t u v k d ih =>
    cases n with
    | zero =>
      rw [pow_zero] at b
      have e : t = 0 := by
        have : base*t = 0 := by omega
        exact (Nat.mul_eq_zero.mp this).resolve_left bp.ne'
      have g := ih (by omega) (n:=0) (by simp [e])
      simp [readPoly,show k = 0 by omega,← g]
    | succ n =>
      have a : k < base := by omega
      have z : t < base^n := by
        rw [pow_succ'] at b
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left _ _) b) (Nat.zero_le _)
      rw [readPoly,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.add_mul_div_left _ _ bp,
        Nat.div_eq_of_lt a,zero_add,ih (by omega) z]

theorem read_cont (n p : ℕ) : Continuous (readPoly n p) := by
  induction n generalizing p with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [show readPoly (n+1) p = fun s => (p%base:ℕ) + s * readPoly n (p/base) s from rfl]
    exact continuous_const.add (continuous_id.mul (ih _))

def common (N : ℕ) := fac N * 20^N
def unitMoment (N k x : ℕ) := fac N / (k+1) * 20^(N-(k+1)) * x^(k+1)

def prim (N x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, p => p%base * unitMoment N k x + prim N x n (k+1) (p/base)

theorem unit_eq {N k : ℕ} (l : k+1 ≤ N) (x : ℕ) :
    (unitMoment N k x:ℝ) = (common N:ℝ) * ((x/20:ℝ)^(k+1)/(k+1:ℝ)) := by
  have e : (fac N / (k+1)) * (k+1) = fac N :=
    Nat.div_mul_cancel (by rw [fac_eq];exact Nat.dvd_factorial (by omega) l)
  have q : (20:ℝ)^(N-(k+1))*20^(k+1)=20^N := by rw [← pow_add,Nat.sub_add_cancel l]
  unfold unitMoment common
  push_cast
  rw [div_pow,← q]
  have z : ((fac N / (k+1):ℕ):ℝ)*(k+1:ℝ) = fac N := by exact_mod_cast e
  field_simp
  linear_combination (20^(N-(k+1))*(x:ℝ)^(k+1)*20^(k+1))*z

theorem prim_eq {N k n : ℕ} (l : k+n ≤ N) (p a b : ℕ) (ab : a ≤ b) :
    (common N:ℝ) * (∫ s in Ioc (a/20:ℝ) (b/20:ℝ), s^k*readPoly n p s) =
    (prim N b n k p:ℝ) - prim N a n k p := by
  have e : (a/20:ℝ) ≤ b/20 := by gcongr
  rw [← intervalIntegral.integral_of_le e]
  induction n generalizing k p with
  | zero => simp [readPoly,prim]
  | succ n ih =>
    have E (s : ℝ) : s^k * readPoly (n+1) p s =
        (p%base:ℕ) * s^k + s^(k+1) * readPoly n (p/base) s := by rw [readPoly,pow_succ];ring
    simp_rw [E]
    rw [intervalIntegral.integral_add (by exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _)
      (by exact ((continuous_id.pow _).mul (read_cont _ _)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,integral_pow,mul_add,ih (by omega)]
    simp only [prim,Nat.cast_add,Nat.cast_mul,unit_eq (show k+1 ≤ N by omega)]
    ring

end GlobalDual
