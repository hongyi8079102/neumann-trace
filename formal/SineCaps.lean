import ArcBoundary

/- The initial boundary integral uses the same parity recursion as finite.py. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 2200000

def sineCap (h : ℝ) : ℕ → ℝ
  | 0 => arccos h
  | 1 => 1-h
  | n+2 => ((n+1:ℝ)*sineCap h n - h*(√(1-h^2))^(n+1))/(n+2:ℝ)

theorem sine_cap_integral {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) (n : ℕ) :
    (∫ t in (0:ℝ)..arccos h, sin t^n) = sineCap h n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sineCap]
  | one =>
    simp only [pow_one,sineCap]
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=arccos h)
      (fun t _ => Real.hasDerivAt_cos t) (continuous_sin.neg.intervalIntegrable _ _ (μ:=volume))
    rw [intervalIntegral.integral_neg,cos_arccos (by linarith) hi,cos_zero] at k
    linarith
  | more n ih _ =>
    have k (t : ℝ) : HasDerivAt (fun t => cos t * sin t^(n+1))
        ((n+1:ℝ)*sin t^n - (n+2:ℝ)*sin t^(n+2)) t := by
      convert (Real.hasDerivAt_cos t).fun_mul ((Real.hasDerivAt_sin t).fun_pow (n+1)) using 1
      push_cast
      rw [pow_succ _ (n+1),pow_succ _ n]
      linear_combination - (n+1:ℝ)*sin t^n * Real.sin_sq_add_cos_sq t
    have i (a : ℕ) := (continuous_sin.pow a).intervalIntegrable 0 (arccos h) (μ:=volume)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=arccos h)
      (fun t _ => k t) (((i n).const_mul _).sub ((i (n+2)).const_mul _))
    rw [intervalIntegral.integral_sub ((i n).const_mul _) ((i (n+2)).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ih,
      cos_arccos (by linarith) hi,sin_arccos,sin_zero,zero_pow (by omega),mul_zero,sub_zero] at e
    rw [sineCap,eq_div_iff (by positivity)]
    linarith only [e]

theorem arc_edge_zero (m : ℕ) (d : ℝ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) :
    rawV m d h 0 = sineCap h (m-1) := by
  simpa only [rawV,arcEdge,pow_zero,mul_one] using sine_cap_integral lo hi (m-1)
end PlaneWave
