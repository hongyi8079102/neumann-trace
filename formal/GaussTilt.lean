import HalfLineProjection
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Coercive Filter Topology
set_option maxHeartbeats 1800000

def gaussD (d : ℕ) (c r : ℝ) := (c/π)^((d:ℝ)/2) * exp (-(c*r^2))
def tiltStep (d : ℕ) := 1/√(d:ℝ)
def slopeK (y : ℝ) := 2*7 + 2*y*7^2
def lossK (y : ℝ) := slopeK y * (2*y) * exp (1/2)

theorem K_freeze {s t y x : ℝ} (hs : 3/20 ≤ s) (ht : 3/20 ≤ t)
    (hy : 0 < y) (hx : 0 ≤ x) :
    K s t y - K s t x ≤ slopeK y * max (y-x) 0 := by
  have u : 0 < s := by linarith
  have v : 0 < t := by linarith
  have e : K s t y - K s t x = (1/s+1/t+(y+x)/(s*t)) * (y-x) := by
    unfold K
    field_simp
    ring
  rw [e]
  rcases le_total x y with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
    have a : 1/s ≤ 7 := by rw [div_le_iff₀ u];linarith
    have b : 1/t ≤ 7 := by rw [div_le_iff₀ v];linarith
    have c : (y+x)/(s*t) ≤ 2*y*7^2 := by
      rw [show (y+x)/(s*t) = (y+x)*(1/s)*(1/t) by ring, sq (7:ℝ),← mul_assoc]
      exact mul_le_mul (mul_le_mul (by linarith) a (by positivity) (by positivity)) b
        (by positivity) (by positivity)
    unfold slopeK
    linarith
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)

theorem tilt_log {a : ℝ} (ha : 0 ≤ a) : a-a^2 ≤ log (1+a) := by
  have h : 0 < 1+a := by positivity
  apply le_trans _ (one_sub_inv_le_log_of_pos h)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ h]
  nlinarith [show 0 ≤ a^3 by positivity]

theorem gauss_tilt {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 < y) (r : ℝ) :
    max (y-(d:ℝ)*r^2/4) 0 * gaussD d (shellRate d y) r ≤
      (2*y*tiltStep d*exp (1/2)) * gaussD d ((1+tiltStep d)*shellRate d y) r := by
  have dp : 0 < (d:ℝ) := by positivity
  let a := tiltStep d
  let c := shellRate d y
  let z := (y-(d:ℝ)*r^2/4)/(2*y*a)
  have ap : 0 < a := by unfold a tiltStep;positivity
  have cp : 0 < c := by unfold c shellRate;positivity
  have aa : (d:ℝ)*a^2 = 1 := by
    unfold a tiltStep
    rw [div_pow, sq_sqrt dp.le,one_pow,mul_one_div,div_self dp.ne']
  have w : z = ((d:ℝ)/2)*a - a*c*r^2 := by
    unfold z c shellRate
    rw [div_eq_iff (by positivity)]
    linear_combination (norm := (field_simp; ring)) ((d:ℝ)*r^2/4-y) * aa
  have l : z + -(c*r^2) ≤ 1/2 + (log (1+a)*((d:ℝ)/2) + -((1+a)*c*r^2)) := by
    rw [w]
    linarith only [aa,mul_le_mul_of_nonneg_right (tilt_log ap.le) dp.le]
  have m : max (y-(d:ℝ)*r^2/4) 0 ≤ 2*y*a*exp z := by
    apply max_le _ (by positivity)
    rw [mul_comm _ (exp z),← div_le_iff₀ (by positivity : 0 < 2*y*a)]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp z)
  change _ * gaussD d c r ≤ (2*y*a*exp (1/2)) * gaussD d ((1+a)*c) r
  refine (mul_le_mul_of_nonneg_right m (by unfold gaussD;positivity : 0 ≤ gaussD d c r)).trans ?_
  unfold gaussD
  rw [mul_div_assoc (1+a),mul_rpow (by positivity) (by positivity),rpow_def_of_pos (by positivity : 0 < 1+a)]
  have g := mul_le_mul_of_nonneg_left (exp_le_exp.mpr l)
    (show 0 ≤ 2*y*a*(c/π)^((d:ℝ)/2) by positivity)
  simp only [exp_add] at g
  linarith only [g]

end PlaneWave
