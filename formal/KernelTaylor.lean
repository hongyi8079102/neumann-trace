import ScaledDual
import ModeFactor
noncomputable section
namespace GlobalDual
open PlaneWave Upper Coercive Real MeasureTheory
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

theorem trunc_error {x a : ℝ} (n : ℕ) (l : 0 ≤ x) (u : x ≤ a) :
    |exp (-x)-truncExp (2*n+1) x| ≤ a^(2*n+2) / ((2*n+2).factorial:ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (trunc_odd n l))]
  have e : truncExp (2*(n+1)) x = truncExp (2*n+1) x +
      x^(2*n+2)/((2*n+2).factorial:ℝ) := by
    unfold truncExp
    rw [Finset.sum_range_succ,(even_two_mul (n+1)).neg_pow]
    rfl
  have h := trunc_even (n+1) l
  rw [e] at h
  exact (sub_le_iff_le_add'.mpr h).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ l u _) (by positivity))

def src (s : ℝ) := truncExp 45 (s/2)

theorem floor_bound {s : ℝ} (h : s ∈ Upper.window) : floorS s ≤ 16 :=
  max_le (by norm_num) h.2

theorem src_error (s : ℝ) (h : s ∈ Upper.window) :
    |floorS s * source s - floorS s * src s| ≤ 1/10^7 := by
  rw [← mul_sub,abs_mul,abs_of_pos (floor_pos _),source,neg_div]
  exact (mul_le_mul (floor_bound h) (trunc_error 22 (by linarith [h.1])
    (show s/2 ≤ 8 by linarith [h.2])) (abs_nonneg _) (by norm_num)).trans
    (by norm_num [Nat.factorial])

def piece (j w : ℝ) (z : Upper.Pair) :=
  w * truncExp 79 ((z.1-z.2)^2/(8*Y j)) * (floorS z.1 + floorS z.2 + 2*Y j)^2

theorem exact_factor (j s t : ℝ) :
    floorS s * mode j (s,t) * floorS t =
      factor j * exp (-((s-t)^2/(8*Y j))) * (floorS s+floorS t+2*Y j)^2 := by
  have a := floor_pos s
  have b := floor_pos t
  simp only [mode,G,K,factor,neg_div,sub_eq_add_neg,exp_add]
  have cancel (u v w e r D m : ℝ) (hu : 0 < u) (hv : 0 < v) :
      u * (w * (e*r/D * (m/(4*u*v)))) * v = w*e/D/4*r*m := by
    rw [div_eq_mul_inv _ D,div_eq_mul_inv _ D]
    rw [show u * (w * (e*r*D⁻¹ * (m/(4*u*v)))) * v = w*e*D⁻¹/4*r*m * (u*u⁻¹) * (v*v⁻¹) by ring,
      mul_inv_cancel₀ hu.ne',mul_inv_cancel₀ hv.ne',mul_one,mul_one]
  exact cancel _ _ _ _ _ _ _ a b

theorem piece_error {j w : ℝ} (lo : 31/20 ≤ Y j) (hi : Y j ≤ 14)
    (q : |w| ≤ 1) (f : |factor j-w| ≤ 5/10^11)
    (s t : ℝ) (a : s ∈ Upper.window) (b : t ∈ Upper.window) :
    |floorS s * mode j (s,t) * floorS t - piece j w (s,t)| ≤ 36/10^8 := by
  let x := (s-t)^2/(8*Y j)
  have p : 0 < Y j := by linarith
  have l : 0 ≤ x := by unfold x;positivity
  have u : x ≤ 21 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    have z : |s-t| ≤ 16 := abs_le.mpr (by constructor <;> linarith [a.1,a.2,b.1,b.2])
    nlinarith only [lo,sq_abs (s-t),pow_le_pow_left₀ (abs_nonneg _) z 2]
  have e : |exp (-x) - truncExp 79 x| ≤ 5/10^11 :=
    (trunc_error 39 l u).trans (by norm_num [Nat.factorial])
  have k : |factor j * exp (-x) - w * truncExp 79 x| ≤ 1/10^10 := by
    rw [show factor j * exp (-x) - w * truncExp 79 x =
      (factor j-w)*exp (-x) + w*(exp (-x)-truncExp 79 x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    exact (add_le_add (mul_le_mul f (exp_le_one_iff.mpr (neg_nonpos.mpr l))
      (exp_pos _).le (by norm_num)) (mul_le_mul q e (abs_nonneg _) zero_le_one)).trans
      (by norm_num)
  rw [exact_factor,piece,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (floorS s + floorS t + 2*Y j))]
  have v : floorS s + floorS t + 2*Y j ≤ 60 := by linarith [floor_bound a,floor_bound b]
  exact (mul_le_mul k (pow_le_pow_left₀ (by linarith [floor_pos s,floor_pos t]) v 2)
    (sq_nonneg _) (by norm_num)).trans (by norm_num)

end GlobalDual
