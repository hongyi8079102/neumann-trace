import HalfLineProjection
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Topology
set_option maxHeartbeats 1600000
variable {d : ℕ}

def depthJac (d : ℕ) (s : ℝ) := (depthRoot d s)^2/d
def depthOf (d : ℕ) (r : ℝ) := (d:ℝ)*(1-r^2)/2

theorem root_cont (hd : 32 < d) : Continuous (depthRoot d) := by
  have k : 0 ≤ ((d:ℝ)-2)/4 := by linarith [show (32:ℝ) < d by exact_mod_cast hd]
  exact (continuous_rpow_const k).comp
    (show Continuous (fun s : ℝ => max (1-2*s/(d:ℝ)) 0) by fun_prop)

theorem jac_cont (hd : 32 < d) : Continuous (depthJac d) :=
  ((root_cont hd).pow 2).div_const _

theorem root_as_radius (d : ℕ) (s : ℝ) :
    depthRoot d s = (shellRadius d s)^(((d:ℝ)-2)/2) := by
  unfold depthRoot shellRadius
  let x := 1-2*s/(d:ℝ)
  have b : √x = √(max x 0) := by
    rcases le_total 0 x with a|a
    · rw [max_eq_left a]
    · rw [max_eq_right a,sqrt_eq_zero_of_nonpos a,sqrt_zero]
  rw [b, sqrt_eq_rpow, ← rpow_mul (le_max_right _ _)]
  unfold x;ring_nf

theorem root_tail (hd : 32 < d) {s : ℝ} (h : (d:ℝ)/2 ≤ s) :
    depthRoot d s = 0 := by
  have a : (32:ℝ) < d := by exact_mod_cast hd
  have e : 1-2*s/d ≤ 0 := by rw [sub_nonpos,le_div_iff₀ (by linarith : (0:ℝ)<d)];linarith
  rw [depthRoot,max_eq_right e,zero_rpow (by linarith : ((d:ℝ)-2)/4 ≠ 0)]

theorem depth_subst (hd : 32 < d) {H : ℝ → ℝ} (c : Continuous H) :
    (∫ r in (0:ℝ)..1, r^(d-1)*H r) =
      ∫ s in Icc (0:ℝ) ((d:ℝ)/2), depthJac d s * H (shellRadius d s) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have v (r : ℝ) : HasDerivAt (depthOf d) (-((d:ℝ)*r)) r := by
    convert ((((hasDerivAt_id' r).pow 2).const_sub 1).const_mul (d:ℝ)).div_const 2 using 1
    norm_num
    ring
  have cr : Continuous (shellRadius d) := by unfold shellRadius;fun_prop
  have w := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
    (fun r _ => v r) (by fun_prop) ((jac_cont hd).mul (c.comp cr))
  rw [show depthOf d 0 = (d:ℝ)/2 by simp [depthOf], show depthOf d 1 = 0 by simp [depthOf],
    intervalIntegral.integral_symm 0 ((d:ℝ)/2)] at w
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ d/2)]
  have u := neg_eq_iff_eq_neg.mp w.symm
  simp only [Function.comp_apply] at u
  rw [u,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  have e : shellRadius d (depthOf d r) = r := by
    rw [shellRadius,depthOf, show 1-2*((d:ℝ)*(1-r^2)/2)/d = r^2 by field_simp,sqrt_sq hr.1]
  simp only [depthJac,root_as_radius,e]
  rw [← rpow_mul_natCast hr.1,show ((d:ℝ)-2)/2 * ((2:ℕ):ℝ) = ((d-2:ℕ):ℝ) by
    rw [Nat.cast_sub (by omega : 2 ≤ d)];push_cast;ring,rpow_natCast,
    show d-1 = d-2+1 by omega,pow_succ]
  field_simp
  ring

end PlaneWave
