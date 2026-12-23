import ShellProduct
import LiftDensity
import Freeze
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Coercive Filter Topology
set_option maxHeartbeats 2500000
variable {d : ℕ}

theorem mode_identity (hd : 32 < d) (g : E d → ℝ) (j : ℝ)
    (x y : ℝ × Dir d) (hx : x.1 ∈ Upper.window) (hy : y.1 ∈ Upper.window) :
    productMode j (depthField g) (x,y) = Coercive.weight j * ballVol d *
      (depthJac d x.1 * depthJac d y.1 * (staticMode (Y j) (shellPoint x,shellPoint y) *
        (g (shellPoint x) * g (shellPoint y)))) := by
  have ex : side (shellPoint x) = x.1 := side_shell hd _ hx x.2
  have ey : side (shellPoint y) = y.1 := side_shell hd _ hy y.2
  have b : 0 ≤ ballVol d / d := div_nonneg measureReal_nonneg (by positivity)
  simp only [productMode,staticMode,staticK,gPair,gaussD,gaussianDistance,ex,ey,
    decomp (floor_pos _) (floor_pos _),depthField,depthJac,shellCoeff,remCoeff,shellMultiplier,
    remWeight,radiusProduct,root_as_radius]
  rw [mul_rpow (show 0 ≤ shellRadius d x.1 from sqrt_nonneg _)
    (show 0 ≤ shellRadius d y.1 from sqrt_nonneg _)]
  have h := sq_sqrt b
  generalize √(ballVol d / d) = v at h ⊢
  ring_nf
  simp only [h]
  ring

theorem transfer_mode (hd : 32 < d) {g : E d → ℝ} (cg : Continuous g) (p : ∀ x, 0 ≤ g x)
    {j : ℝ} (hj : 0 < j) :
    shellMode j (depthField g) ≤ Coercive.weight j * ballVol d * pairCost g (staticMode (Y j)) := by
  have c := static_cont d (Y j)
  have a : 0 < Y j := by unfold Y;positivity
  let F := fun z : EP d => staticMode (Y j) z * (g z.1*g z.2)
  have f : Continuous F := by unfold F;fun_prop
  have q (z : EP d) : 0 ≤ F z :=
    mul_nonneg (static_pos a z (by omega)) (mul_nonneg (p _) (p _))
  have k := mul_le_mul_of_nonneg_left (cut_pair hd f q)
    (show 0 ≤ Coercive.weight j * ballVol d from mul_nonneg (by unfold Coercive.weight;positivity)
      measureReal_nonneg)
  refine le_trans (le_of_eq ?_) k
  rw [mode_product hd j (field_cont hd cg),← integral_const_mul]
  have w : ∀ᵐ z ∂shellMeasure d, z.1 ∈ Upper.window :=
    (pair_support (ae_restrict_mem (μ:=volume) measurableSet_Icc)
      (Eventually.of_forall (f:=ae (surface d)) fun _ => True.intro)).mono fun _ h => h.1
  apply integral_congr_ae
  filter_upwards [pair_support w w] with z hz
  exact mode_identity hd g j _ _ hz.1 hz.2

end PlaneWave
