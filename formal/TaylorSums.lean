import Truncated
import BallMoments

noncomputable section
namespace PlaneWave
open Real MeasureTheory Metric Set
variable {d : ℕ} [NeZero d]
set_option maxHeartbeats 2200000

def capMoment (d : ℕ) [NeZero d] (y : ℝ) (j : ℕ) :=
  (∫ x in cap d y, (sliceDepth y x)^j) / ballVol d

def lowerSum (d n : ℕ) := ∑ j ∈ Finset.range (2*n+2),
  coeffExp (decay d) j * (offset d * unitMoment d j + unitMoment d (j+1))

def upperSum (d : ℕ) [NeZero d] (y : ℝ) (n : ℕ) := ∑ j ∈ Finset.range (2*n+1),
  coeffExp (2*decay d) j * ((offset d+y)^2 * capMoment d y j +
    2*(offset d+y)*capMoment d y (j+1) + capMoment d y (j+2))

theorem lower_sum_exact (d : ℕ) [NeZero d] (n : ℕ) :
    ballVol d * lowerSum d n =
    polyIntegral (ball (0:E d) 1) level (fun x => offset d+level x) (decay d) (2*n+1) := by
  rw [poly_integral_sum isBounded_ball (by unfold level; fun_prop) (by unfold level; fun_prop),
    lowerSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have k (m : ℕ) : IntegrableOn (fun x : E d => (level x)^m) (ball 0 1) :=
    on_bounded isBounded_ball (by unfold level; fun_prop)
  have e (x : E d) : (offset d+level x)*level x^j = offset d*level x^j + level x^(j+1) := by ring
  simp_rw [e]
  rw [integral_add ((k j).const_mul _) (k (j+1)),integral_const_mul,ball_moment,ball_moment]
  ring

theorem lower_sum_bound (hd : d ≤ 41) (n : ℕ) :
    ballVol d * lowerSum d n ≤ unitMass d := by
  rw [lower_sum_exact]
  exact mass_truncated hd n

theorem cap_expand {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    (∫ x in cap d y, (offset d+y+sliceDepth y x)^2*sliceDepth y x^j) =
    ballVol d * ((offset d+y)^2*capMoment d y j +
      2*(offset d+y)*capMoment d y (j+1) + capMoment d y (j+2)) := by
  let a := offset d+y
  have k (m : ℕ) : IntegrableOn (fun x => (sliceDepth y x)^m) (cap d y) :=
    on_bounded (cap_bounded d hy) (by unfold sliceDepth level; fun_prop)
  have e (t : ℝ) : (a+t)^2*t^j = a^2*t^j + 2*a*t^(j+1) + t^(j+2) := by ring
  have i := (k j).const_mul (a^2)
  have l := (k (j+1)).const_mul (2*a)
  change (∫ x in cap d y, (a+sliceDepth y x)^2*sliceDepth y x^j) = _
  simp_rw [e]
  erw [integral_add (i.add l) (k (j+2))]
  simp only [Pi.add_apply]
  rw [integral_add i l,integral_const_mul,integral_const_mul]
  have p := ball_positive d
  unfold capMoment a
  field_simp

theorem upper_sum_bound (hd : d ≤ 41) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    midIntegral (axis d y) ≤ ballVol d * upperSum d y n := by
  refine (lens_truncated hd hy n).trans (le_of_eq ?_)
  rw [poly_integral_sum (cap_bounded d hy) (by unfold sliceDepth level; fun_prop)
    (by unfold sliceDepth level; fun_prop),upperSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cap_expand hy]
  ring

theorem finite_endpoint (hd : d ≤ 41) {y : ℝ} (hy : 0 ≤ y) {n : ℕ}
    (p : 0 < lowerSum d n) (m : ℕ) :
    scalarLens d y ≤ upperSum d y m / ((radius d)^d * (lowerSum d n)^2) := by
  have w := ball_positive d
  have r := (radius_range d).1
  have j := lower_sum_bound hd n
  have h := upper_sum_bound hd hy m
  have q : 0 ≤ midIntegral (axis d y) := integral_nonneg (mid_nonneg _)
  have k : 0 < unitMass d := lt_of_lt_of_le (by positivity) j
  have u := mul_nonneg (pow_nonneg r.le d)
    (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) j 2))
  unfold scalarLens scaledRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have v : 0 ≤ upperSum d y m := nonneg_of_mul_nonneg_right (q.trans h) w
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ ballVol d*(radius d)^d*(lowerSum d n)^2 by positivity),mul_nonneg v u]
end PlaneWave
