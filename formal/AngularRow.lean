import SphereGamma
import SpherePolar
import SphereSchur

noncomputable section
namespace PlaneWave
open MeasureTheory Metric Real Set Upper Filter
open scoped RealInnerProductSpace
set_option maxHeartbeats 1700000
variable {m : ℕ} {L : ℝ}

theorem sphere_exponential (hm : 3 ≤ m) (hl : 0 < L) :
    (L/(2*π))^((m:ℝ)/2) *
      (∫ u, exp (-(L*(1-(u:E (m+1)) 0))) ∂surface (m+1)) =
      angularFactor (angularDegree (m+1)) (1/(2*L)) := by
  haveI : NeZero m := ⟨by omega⟩
  let F := fun x => exp (-(L*max 0 (1-x)))
  have a : Continuous F := by unfold F;fun_prop
  have b (u : ℝ) : ‖F u‖ ≤ 1 := by
    unfold F; rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have e (u : Dir (m+1)) : exp (-(L*(1-(u:E (m+1)) 0))) = F ((u:E (m+1)) 0) := by
    have t := PiLp.norm_apply_le (u:E (m+1)) 0
    rw [mem_sphere_zero_iff_norm.mp u.property,Real.norm_eq_abs] at t
    unfold F
    rw [max_eq_right (sub_nonneg.mpr ((le_abs_self _).trans t))]
  have f (t : ℝ) : F (cos t) = exp (-(L*(1-cos t))) := by
    unfold F
    rw [max_eq_right (sub_nonneg.mpr (cos_le_one t))]
  simp_rw [e,sphere_polar a b,f]
  let k := angularDegree (m+1)
  have p : k+1 = (m:ℝ)/2 := by unfold k angularDegree;push_cast;ring
  have g := angular_change hm hl
  dsimp only at g
  rw [p] at g
  have t : (L/(2*π))^((m:ℝ)/2) * (2*π^((m:ℝ)/2)) = (L/2)^k * L := by
    rw [show L/(2*π) = (L/2)/π by ring,div_rpow (by positivity) pi_pos.le,
      ← p,rpow_add_one (by positivity : L/2 ≠ 0)]
    field_simp
  apply mul_right_cancel₀ (show Gamma ((m:ℝ)/2) ≠ 0 by positivity)
  rw [← g,← t,← area_gamma]
  ring

def gaussianDistance (c x : ℝ) := exp (-(c*x^2))

theorem gaussian_row (hm : 3 ≤ m) {c r t : ℝ} (hc : 0 < c) (hr : 0 < r) (ht : 0 < t)
    (p : Dir (m+1)) :
    ((2*c*r*t)/(2*π))^((m:ℝ)/2) *
      (∫ v, shellPair r t (gaussianDistance c) (p,v) ∂surface (m+1)) =
      exp (-(c*(r-t)^2)) * angularFactor (angularDegree (m+1)) (1/(2*(2*c*r*t))) := by
  let u : Dir (m+1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have e (v : Dir (m+1)) : shellPair r t (gaussianDistance c) (u,v) =
      exp (-(c*(r-t)^2))*exp (-(2*c*r*t*(1-(v:E (m+1)) 0))) := by
    have w : ⟪(u:E (m+1)),(v:E (m+1))⟫ = (v:E (m+1)) 0 := by
      simp [u,EuclideanSpace.inner_single_left]
    unfold shellPair gaussianDistance
    simp only [norm_sub_sq_real,norm_smul,mem_sphere_zero_iff_norm.mp u.property,
      mem_sphere_zero_iff_norm.mp v.property,real_inner_smul_left,real_inner_smul_right,
      Real.norm_eq_abs,mul_one,sq_abs,w,← exp_add]
    ring_nf
  have k : Continuous (gaussianDistance c) := by unfold gaussianDistance;fun_prop
  rw [shell_rows k r t p u]
  simp_rw [e,integral_const_mul]
  rw [mul_left_comm,sphere_exponential hm (by positivity)]

end PlaneWave
