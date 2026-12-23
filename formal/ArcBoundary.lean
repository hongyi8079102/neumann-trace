import CapSection

/- Recurrence for the two moving spherical boundary caps. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3000000
variable {m : ℕ} [NeZero m]

def arcEdge (m : ℕ) (d h : ℝ) (j : ℕ) (t : ℝ) :=
  sin t^(m-1) * (d*h*(cos t-h))^j

def rawV (m : ℕ) (d h : ℝ) (j : ℕ) :=
  ∫ t in (0:ℝ)..arccos h, arcEdge m d h j t

theorem arc_edge_continuous (m : ℕ) (d h : ℝ) (j : ℕ) : Continuous (arcEdge m d h j) := by
  unfold arcEdge
  fun_prop

theorem arc_edge_deriv (d h t : ℝ) (j : ℕ) :
    HasDerivAt (fun x => d*h*sin x^m * (d*h*(cos x-h))^j)
      ((m+(j:ℝ))*arcEdge m d h (j+1) t + (m+2*(j:ℝ))*(d*h^2)*arcEdge m d h j t -
        (j:ℝ)*(d*h^2)*(d-d*h^2)*arcEdge m d h (j-1) t) t := by
  have e : sin t^m = sin t^(m-1)*sin t := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))]
  have k := (((Real.hasDerivAt_sin t).fun_pow m).const_mul (d*h)).fun_mul
    ((((Real.hasDerivAt_cos t).sub_const h).const_mul (d*h)).fun_pow j)
  convert k using 1
  unfold arcEdge
  rw [e]
  cases j with
  | zero => simp; ring
  | succ j =>
    push_cast
    simp only [pow_succ _ j,pow_succ _ (j+1)]
    linear_combination (j+1:ℝ)*(d*h)^2*sin t^(m-1)*(d*h*(cos t-h))^j *
      Real.sin_sq_add_cos_sq t

theorem arc_edge_balance (d : ℝ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) (j : ℕ) :
    (m+(j:ℝ))*rawV m d h (j+1) + (m+2*(j:ℝ))*(d*h^2)*rawV m d h j -
        (j:ℝ)*(d*h^2)*(d-d*h^2)*rawV m d h (j-1) =
      d*h*sin (arccos h)^m * (0:ℝ)^j := by
  have i (k : ℕ) := (arc_edge_continuous m d h k).intervalIntegrable (0:ℝ) (arccos h)
    (μ := volume)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=arccos h)
    (fun t _ => arc_edge_deriv (m:=m) d h t j)
    ((((i (j+1)).const_mul _).add ((i j).const_mul _)).sub ((i (j-1)).const_mul _))
  rw [intervalIntegral.integral_sub (((i (j+1)).const_mul _).add ((i j).const_mul _))
    ((i (j-1)).const_mul _), intervalIntegral.integral_add ((i (j+1)).const_mul _)
    ((i j).const_mul _)] at e
  simpa only [rawV, intervalIntegral.integral_const_mul,cos_arccos (by linarith) hi,
    sub_self,sin_zero,zero_pow (NeZero.ne m),mul_zero,zero_mul,sub_zero] using e

theorem arc_edge_first (d : ℝ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) :
    rawV m d h 1 = d*h*sin (arccos h)^m / m - d*h^2*rawV m d h 0 := by
  have e := arc_edge_balance (m:=m) d lo hi 0
  norm_num at e
  rw [eq_sub_iff_add_eq,eq_div_iff (dim_pos m).ne']
  linarith only [e]

theorem arc_edge_step (d : ℝ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) (j : ℕ) :
    rawV m d h (j+2) =
      d*h^2*((j+1:ℝ)*(d-d*h^2)*rawV m d h j -
        (m+2*(j+1:ℝ))*rawV m d h (j+1))/(m+(j+1:ℝ)) := by
  have e := arc_edge_balance (m:=m) d lo hi (j+1)
  rw [Nat.add_sub_cancel,zero_pow (by omega),mul_zero] at e
  push_cast at e
  rw [eq_div_iff (by positivity)]
  linarith only [e]
end PlaneWave
