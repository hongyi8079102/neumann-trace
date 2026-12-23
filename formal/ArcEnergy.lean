import StripeSlope
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Filter Complex
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

theorem chord (t : ℝ) : normSq (Complex.exp (↑(2*t) * I) - 1) = 4 * Real.sin t ^ 2 := by
  rw [normSq_sub,normSq_eq_norm_sq,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,I_re,mul_zero,Complex.ofReal_im,zero_mul,
    sub_zero,Real.exp_zero,one_pow,map_one,mul_one,
    Complex.exp_ofReal_mul_I_re,Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq t]

def primitive (n : ℤ) :=
  (1:ℂ) / (-2 * ↑π * I * n) * (Complex.exp (↑(2 * (-(π * n * fill))) * I) - 1)

theorem primitive_energy (j : ℕ) :
    2 * normSq (primitive (↑j+1)) = fill * stripeWeight j := by
  rw [primitive,normSq_mul,normSq_div,normSq_one,chord,Real.sin_neg,neg_sq,
    normSq_mul,normSq_intCast,normSq_mul,normSq_I,normSq_mul,normSq_ofReal]
  unfold stripeWeight Coercive.weight fill
  push_cast
  norm_num [Complex.normSq_neg,Complex.normSq_ofNat]
  field_simp
  ring

theorem pair_series {f : ℤ → ℝ} {m t : ℝ}
    (a : HasSum f m) (z : f 0 = fill^2)
    (e : ∀ j : ℕ, f (↑j+1) + f (-(↑j+1)) = mode j t) :
    HasSum (fun j => mode j t) (m - fill^2) := by
  have h := (hasSum_nat_add_iff' 1).mpr a.nat_add_neg
  have b : m + f 0 - (f 0 + f 0) = m - fill^2 := by rw [z];ring
  simpa only [Finset.sum_range_one,Nat.cast_zero,neg_zero,b,Nat.cast_add,Nat.cast_one,e] using h

theorem mode_series {c : ℤ → ℂ} {m t : ℝ}
    (z : c 0 = ↑fill) (neg : ∀ n, c (-n) = conj (c n))
    (p : ∀ n, n ≠ 0 → c n = primitive n)
    (s : HasSum (fun n : ℤ => normSq (c n) * Real.cos ((n:ℝ)*t)) m) :
    HasSum (fun j => mode j t) (m - fill^2) := by
  refine pair_series s ?_ ?_
  · simp [z,Complex.normSq_ofReal,sq]
  intro j
  rw [neg,Complex.normSq_conj,Int.cast_neg,neg_mul,Real.cos_neg,← two_mul,← mul_assoc,
    p _ (by omega),primitive_energy]
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_one,mode]

theorem shifted_real (c a b : ℂ) :
    (conj (a*c) * (b*c)).re = normSq c * (conj a * b).re := by
  rw [map_mul,show conj a * conj c * (b*c) = c * conj c * (conj a*b) by ring,
    Complex.mul_conj,Complex.re_ofReal_mul]

end Mosaic
