import ArcDisk
import ArcBoundary

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3500000
variable {m : ℕ} [NeZero m]

def arcSlice (m : ℕ) (d h : ℝ) (j : ℕ) (t : ℝ) := d * sin t * disk m d h j t
def rawI (m : ℕ) (d h : ℝ) (j : ℕ) :=
  ∫ t in (0:ℝ)..arccos h, arcSlice m d h j t

theorem arc_slice_continuous (d h : ℝ) (j : ℕ) : Continuous (arcSlice m d h j) :=
  (continuous_const.mul continuous_sin).mul (disk_continuous d h j)

theorem arc_flux {d : ℝ} (hd : d = (m:ℝ)+1) (h t : ℝ) (j : ℕ) :
    HasDerivAt (fun x => d*(cos x-h)*disk m d h j x)
      ((d-d*h^2)*arcEdge m d h j t - arcEdge m d h (j+1) t +
        (j:ℝ)*(d-d*h^2)*arcSlice m d h (j-1) t -
        (d+2*(j:ℝ))*arcSlice m d h j t) t := by
  convert (((Real.hasDerivAt_cos t).sub_const h).const_mul d).fun_mul
    (disk_deriv (m:=m) d h t j) using 1
  subst d
  have q := disk_identity (m:=m) (m+1) h t j
  rw [show sin t^m = sin t^(m-1)*sin t by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))]] at q
  unfold arcSlice arcEdge arcB
  unfold arcA arcB at q
  rw [pow_succ _ j]
  linear_combination
    - ((m:ℝ)+1)*sin t * q -
      ((m:ℝ)+1)*sin t^(m-1)*(((m:ℝ)+1)*h*(cos t-h))^j * Real.sin_sq_add_cos_sq t

theorem arc_balance {d h : ℝ} (hd : d = (m:ℝ)+1) (lo : 0 ≤ h) (hi : h ≤ 1) (j : ℕ) :
    (d+2*(j:ℝ))*rawI m d h j =
      (d-d*h^2)*(rawV m d h j + j*rawI m d h (j-1)) - rawV m d h (j+1) := by
  have i (k : ℕ) := (arc_slice_continuous (m:=m) d h k).intervalIntegrable
    0 (arccos h) (μ:=volume)
  have v (k : ℕ) := (arc_edge_continuous m d h k).intervalIntegrable 0 (arccos h) (μ:=volume)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=arccos h)
    (fun t _ => arc_flux hd h t j)
    (((((v j).const_mul _).sub (v (j+1))).add ((i (j-1)).const_mul _)).sub ((i j).const_mul _))
  rw [intervalIntegral.integral_sub ((((v j).const_mul _).sub (v (j+1))).add
      ((i (j-1)).const_mul _)) ((i j).const_mul _),
    intervalIntegral.integral_add (((v j).const_mul _).sub (v (j+1))) ((i (j-1)).const_mul _),
    intervalIntegral.integral_sub ((v j).const_mul _) (v (j+1))] at e
  have z : disk m d h j 0 = 0 := by simp [disk,zero_pow (NeZero.ne m)]
  simp only [intervalIntegral.integral_const_mul,cos_arccos (by linarith) hi,
    sub_self,z,mul_zero,zero_mul] at e
  unfold rawI rawV
  linarith only [e]
end PlaneWave
