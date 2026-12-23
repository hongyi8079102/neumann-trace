import Base
noncomputable section
namespace Envelope
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Real
def series (x : ℝ) :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040

theorem series_le {x : ℝ} (hx : 0 ≤ x) : series x ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold series
  linarith only [h]

def H (m b δ τ y : ℝ) :=
  (1-m)*(2-exp (-3*τ*y))+m*(1+16*b*y/9-8*b^2*y^2/9)*exp (-δ*y)

def test (m k x : ℝ) :=
  (1+9/5*x)*(2*(1-m)*series x + m*(1+16*k*x/9-8*k^2*x^2/9))-(1-m)

theorem sufficient {m b δ τ y : ℝ} (hm : m ≤ 1) (hd : 0 < δ)
    (ht : 14/5*δ ≤ 3*τ) (hy : 0 ≤ y)
    (h : 0 < test m (b/δ) (δ*y)) : 0 < H m b δ τ y := by
  let x := δ*y
  have hx : 0 ≤ x := mul_nonneg hd.le hy
  have hc : 0 < 1+9/5*x := by positivity
  have p : 1+9/5*x ≤ exp (3*τ*y-x) := by
    have hr := mul_le_mul_of_nonneg_right ht hy
    have hv : 9/5*x ≤ 3*τ*y-x := by unfold x; linarith
    exact (add_comm _ _).le.trans ((add_one_le_exp _).trans (exp_le_exp.mpr hv))
  have g : exp (-3*τ*y+x)*(1+9/5*x) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left p (exp_pos (-3*τ*y+x)).le).trans
    rw [← exp_add,show -3*τ*y+x+(3*τ*y-x) = 0 by ring,exp_zero]
  have a := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hm)
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (series_le hx) (show 0 ≤ 2*(1-m) by linarith)) hc.le
  have iden : 1+16*(b/δ)*(δ*y)/9-8*(b/δ)^2*(δ*y)^2/9 =
      1+16*b*y/9-8*b^2*y^2/9 := by field_simp; ring
  unfold test at h
  rw [iden] at h
  have e : H m b δ τ y * exp x =
      (1-m)*(2*exp x-exp (-3*τ*y+x))+m*(1+16*b*y/9-8*b^2*y^2/9) := by
    unfold H
    rw [add_mul,mul_assoc (1-m) _ (exp x),mul_assoc _ (exp (-δ*y)) (exp x),
      sub_mul 2 (exp (-3*τ*y)) (exp x),← exp_add,← exp_add]
    rw [show -δ*y+x = 0 by unfold x; ring,exp_zero]
    ring
  apply pos_of_mul_pos_left _ (mul_pos (exp_pos x) hc).le
  rw [← mul_assoc,e]
  change 0 < (1+9/5*x)*(2*(1-m)*series x+m*(1+16*b*y/9-8*b^2*y^2/9))-(1-m) at h
  linarith only [a,t,h]

-- The two charts cover [0,r) and [r,∞). Both pullbacks have positive
-- coefficients after clearing denominators, which ring_nf checks exactly.
theorem charts (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (lo : ∀ t : ℝ, 0 ≤ t → 0 < f (r*t/(1+t)))
    (hi : ∀ t : ℝ, 0 ≤ t → 0 < f (t+r))
    {x : ℝ} (hx : 0 ≤ x) : 0 < f x := by
  rcases lt_or_ge x r with h|h
  · have hp := sub_pos.mpr h
    have eq : r*(x/(r-x))/(1+x/(r-x)) = x := by field_simp
    exact eq ▸ lo _ (div_nonneg hx hp.le)
  · simpa using hi (x-r) (sub_nonneg.mpr h)

theorem poly0 {x : ℝ} (hx : 0 ≤ x) : 0 < test (99/500) ((1/2)/(223/2000)) x := by
  refine charts (test (99/500) ((1/2)/(223/2000))) (209/100) (by norm_num) ?_ ?_ hx
  · intro t ht; unfold test series; field_simp; rw [← sub_pos]; ring_nf; positivity
  · intro t ht; unfold test series; ring_nf; positivity

theorem row0 {y τ : ℝ} (hy : 0 ≤ y) (ht : (9/80) ≤ τ) :
    0 < H (99/500) (1/2) (223/2000) τ y :=
  sufficient (by norm_num) (by norm_num) (by linarith) hy (poly0 (by positivity))

theorem poly1 {x : ℝ} (hx : 0 ≤ x) : 0 < test (11/50) ((251/500)/(29/250)) x := by
  refine charts (test (11/50) ((251/500)/(29/250))) (113/50) (by norm_num) ?_ ?_ hx
  · intro t ht; unfold test series; field_simp; rw [← sub_pos]; ring_nf; positivity
  · intro t ht; unfold test series; ring_nf; positivity

theorem row1 {y τ : ℝ} (hy : 0 ≤ y) (ht : (109/1000) ≤ τ) :
    0 < H (11/50) (251/500) (29/250) τ y :=
  sufficient (by norm_num) (by norm_num) (by linarith) hy (poly1 (by positivity))

theorem poly2 {x : ℝ} (hx : 0 ≤ x) : 0 < test (213/1000) ((4857/10000)/(11/100)) x := by
  refine charts (test (213/1000) ((4857/10000)/(11/100))) (113/50) (by norm_num) ?_ ?_ hx
  · intro t ht; unfold test series; field_simp; rw [← sub_pos]; ring_nf; positivity
  · intro t ht; unfold test series; ring_nf; positivity

theorem row2 {y τ : ℝ} (hy : 0 ≤ y) (ht : (2143/20000) ≤ τ) :
    0 < H (213/1000) (4857/10000) (11/100) τ y :=
  sufficient (by norm_num) (by norm_num) (by linarith) hy (poly2 (by positivity))
end Envelope
