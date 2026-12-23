import Envelope
namespace Tails
open Real Envelope
set_option maxHeartbeats 2000000

-- An exact endpoint calculation plus a global tangent bound.
theorem quadratic {D s x E : ℝ} (hx : 49 ≤ x) (hs : 0 ≤ s)
    (hd : 2 ≤ D*49) (he : 0 < E) (h : E ≤ exp (D*49)) :
    (x+s)^2*exp (-D*x) ≤ (49+s)^2/E := by
  let u := D*(x-49)/2
  have hg : x+s ≤ (49+s)*exp u := by
    have up := mul_le_mul_of_nonneg_left (add_one_le_exp u) (show 0 ≤ 49+s by linarith)
    have hv := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hx)
    have dd : 0 ≤ D := by linarith
    have p := mul_nonneg (mul_nonneg dd hs) (sub_nonneg.mpr hx)
    unfold u at up
    linarith only [up,hv,p]
  have hh := mul_le_mul (pow_le_pow_left₀ (show 0 ≤ x+s by linarith) hg 2) h
    he.le (sq_nonneg _)
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) he]
  apply hh.trans
  rw [mul_pow,mul_assoc, sq (exp u),← exp_add,← exp_add,
    show u+u+D*49 = D*x by unfold u; ring]

theorem tailH {m b δ τ y E : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hb : 0 ≤ b)
    (ht : 0 ≤ τ) (hy : 49 ≤ y) (hd : 2 ≤ δ*49) (he : 0 < E)
    (e : E ≤ exp (δ*49)) (k : 28/100 < 1-m-8*m*b^2/9 * ((49:ℝ)^2/E)) :
    28/100 < H m b δ τ y := by
  have py : 0 ≤ y := by linarith
  have r := quadratic hy (le_refl (0:ℝ)) hd he e
  rw [add_zero,add_zero] at r
  have r1 := mul_le_mul_of_nonneg_left r (show 0 ≤ 8*m*b^2/9 by positivity)
  have r2 := mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (show -3*τ*y ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht) py))
    (sub_nonneg.mpr hm')
  have r3 : 0 ≤ m*(1+16*b*y/9)*exp (-δ*y) := by positivity
  unfold H
  linarith only [k,r1,r2,r3]

theorem row0 {y τ : ℝ} (hy : 49 ≤ y) (ht : 0 ≤ τ) :
    28/100 < H (198/1000) (1/2) (1115/10000) τ y := by
  apply tailH (E:=210) (by norm_num) (by norm_num) (by norm_num) ht hy
    (by norm_num) (by norm_num) _ (by norm_num)
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]
theorem row1 {y : ℝ} (hy : 49 ≤ y) :
    28/100 < H (22/100) (502/1000) (116/1000) (109/1000) y := by
  apply tailH (E:=250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy
    (by norm_num) (by norm_num) _ (by norm_num)
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]
theorem row2 {y : ℝ} (hy : 49 ≤ y) :
    28/100 < H (213/1000) (4857/10000) (11/100) (10715/100000) y := by
  apply tailH (E:=213) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy
    (by norm_num) (by norm_num) _ (by norm_num)
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 12)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem high_tail {y : ℝ} (hy : 49 ≤ y) :
    9*(y+5)^2*exp (-(1/2-10715/100000)*y) <
    5000/3617*H (213/1000) (4857/10000) (11/100) (10715/100000) y := by
  have he : (70000:ℝ) ≤ exp ((1/2-10715/100000)*49) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h := quadratic hy (show (0:ℝ) ≤ 5 by norm_num) (by norm_num) (by norm_num) he
  linarith only [h,row2 hy]
end Tails
