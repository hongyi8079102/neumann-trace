import DepthPair
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Coercive Filter Topology Metric
set_option maxHeartbeats 1900000
variable {d : ℕ}

def productMode (j : ℝ) (f : ShellField d) (x : (ℝ × Dir d) × (ℝ × Dir d)) :=
  (shellCoeff d j (x.1.1,x.2.1) + remCoeff d j (x.1.1,x.2.1)) *
    (gaussianDistance (shellRate d (Y j)) ‖shellPoint x.1 - shellPoint x.2‖ * (f x.1 * f x.2))

theorem mode_product (hd : 32 < d) (j : ℝ) {f : ℝ × Dir d → ℝ} (c : Continuous f) :
    shellMode j f = ∫ z, productMode j f z ∂(shellMeasure d).prod (shellMeasure d) := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let J := fun z : Pair × (Dir d × Dir d) => productMode j f ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have a := (coeff_cont hd j).1
  have b := (coeff_cont hd j).2
  have u := shell_point_cont d
  have h := orbit_cont c (Y j)
  have cj : Continuous J := by unfold J productMode gaussianDistance;fun_prop
  have i : Integrable J (μ₂.prod (angularVol d)) := compact_average
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ)
    (pair_support window_ae (Eventually.of_forall fun _ => trivial)) cj
  rw [shellMode,shellGood_orbit hd j c,cross_prod_integral μ₁ (surface d)]
  change _ + (∫ z, remCoeff d j z * orbit (Y j) f z ∂μ₂) = ∫ z, J z ∂μ₂.prod (angularVol d)
  rw [← integral_add (kernel_integrable (a.mul h)) (kernel_integrable (b.mul h)),integral_prod _ i]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [← add_mul,orbit,← integral_const_mul]
  rfl

theorem side_shell (hd : 32 < d) (s : ℝ) (hs : s ∈ Upper.window) (u : Dir d) :
    side (shellPoint (s,u)) = s := by
  have p := shell_radius_pos hd hs
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  simp only [side,deficit,shellPoint,norm_smul,Real.norm_eq_abs,abs_of_pos p,
    mem_sphere_zero_iff_norm.mp u.property,mul_one]
  rw [shellRadius,sq_sqrt (sqrt_pos.mp p).le]
  field_simp

end PlaneWave
