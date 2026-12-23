import Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace Bands
open Real Set
set_option maxHeartbeats 3000000
def F (z q : ℝ) :=
  (1-3*z)/(2*z)*log (1-z*q) + q/2 +
    (z/4)*(q-3)^2 + (z^2/12)*((q-3)^2*(2*q+3))
def slopeF (z q : ℝ) := (3-q)*z^3*q^2/(2*(1-z*q))

theorem F_deriv {z q : ℝ} (hz : 0 < z) (h : z*q < 1) :
    HasDerivAt (F z) (slopeF z q) q := by
  have a := hasDerivAt_id' q
  have b := ((a.const_mul z).const_sub 1).log (sub_ne_zero.mpr h.ne')
  have c := (a.sub_const 3).fun_pow 2
  have e := (((b.const_mul ((1-3*z)/(2*z))).add
    (a.div_const 2)).add (c.const_mul (z/4))).add
    ((c.fun_mul ((a.const_mul 2).add_const 3)).const_mul (z^2/12))
  convert e using 1
  unfold slopeF
  have hp := sub_pos.mpr h
  norm_num
  field_simp
  ring

theorem peak {z q : ℝ} (hz : 0 < z) (h₁ : z*3 < 1) (h : z*q < 1) :
    F z q ≤ F z 3 := by
  have aux (a b : ℝ) (hab : a < b) (hb : z*b < 1) :
      ∃ c ∈ Ioo a b, slopeF z c = (F z b - F z a)/(b-a) := by
    have der (t : ℝ) (ht : t ≤ b) := F_deriv hz
      ((mul_le_mul_of_nonneg_left ht hz.le).trans_lt hb)
    exact exists_hasDerivAt_eq_slope (F z) (slopeF z) hab
      (fun t ht => (der t ht.2).continuousAt.continuousWithinAt) (fun t ht => der t ht.2.le)
  rcases lt_trichotomy q 3 with hq|hq|hq
  · obtain ⟨c,hc,e⟩ := aux _ _ hq h₁
    have b := sub_pos.mpr ((mul_lt_mul_of_pos_left hc.2 hz).trans h₁)
    have g := sub_pos.mpr hc.2
    have p : 0 ≤ slopeF z c := by unfold slopeF; positivity
    have t := (eq_div_iff (sub_pos.mpr hq).ne').mp e
    linarith only [t,mul_nonneg p (sub_pos.mpr hq).le]
  · rw [hq]
  · obtain ⟨c,hc,e⟩ := aux _ _ hq h
    have b := sub_pos.mpr ((mul_lt_mul_of_pos_left hc.2 hz).trans h)
    have p : slopeF z c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hc.1.le) (by positivity)) (sq_nonneg c)) (by positivity)
    have t := (eq_div_iff (sub_pos.mpr hq).ne').mp e
    linarith only [t,mul_nonpos_of_nonpos_of_nonneg p (sub_pos.mpr hq).le]

theorem exp2 {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; norm_num
  let f := fun t : ℝ => exp (-t)+t-t^2/2
  let g := fun t : ℝ => -exp (-t)+1-t
  have der (t : ℝ) : HasDerivAt f (g t) t := by
    have a := hasDerivAt_id' t
    convert ((a.neg.exp.add a).sub ((a.fun_pow 2).div_const 2)) using 1
    unfold g
    norm_num
  obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
  have neg : g t ≤ 0 := by unfold g; linarith only [add_one_le_exp (-t)]
  have u := (eq_div_iff (sub_pos.mpr h).ne').mp e
  have r : f x ≤ f 0 := by linarith only [u,mul_nonpos_of_nonpos_of_nonneg neg hx]
  unfold f at r
  rw [neg_zero,exp_zero] at r
  linarith

theorem expansion (D z : ℝ) :
    let x := z*D^2/4+z^2*D^2*(2*D+9)/12
    1-x+x^2/2 =
      1 - D^2/4*z + (D^4/32-3*D^2/4-D^3/6)*z^2 +
      (3*D^4/16+D^5/24)*z^3+(9*D^4/32+D^5/8+D^6/72)*z^4 := by
  dsimp
  ring

theorem bernstein4 (p q r s t x : ℝ) (a : 0 ≤ x) (b : x ≤ 1)
    (h₀ : p < 0) (h₁ : p+q/4 < 0) (h₂ : p+q/2+r/6 < 0)
    (h₃ : p+3*q/4+r/2+s/4 < 0) (h₄ : p+q+r+s+t < 0) :
    p+q*x+r*x^2+s*x^3+t*x^4 < 0 := by
  have h := sub_nonneg.mpr b
  have e : p+q*x+r*x^2+s*x^3+t*x^4 =
      p*(1-x)^4 + (p+q/4)*(4*x*(1-x)^3) + (p+q/2+r/6)*(6*x^2*(1-x)^2)
      + (p+3*q/4+r/2+s/4)*(4*x^3*(1-x)) + (p+q+r+s+t)*x^4 := by ring
  rcases a.eq_or_lt with hl|hl
  · rw [← hl]; simpa using h₀
  rw [e]
  exact add_neg_of_nonpos_of_neg (add_nonpos (add_nonpos (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg h₀.le (by positivity))
    (mul_nonpos_of_nonpos_of_nonneg h₁.le (by positivity)))
    (mul_nonpos_of_nonpos_of_nonneg h₂.le (by positivity)))
    (mul_nonpos_of_nonpos_of_nonneg h₃.le (by positivity))) (mul_neg_of_neg_of_pos h₄ (by positivity))
end Bands
