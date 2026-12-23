import RationalSeed
import SmoothChoice
import FactorCut

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


theorem quartic_of_blend {s u z : ℝ} (sl : 0 ≤ s) (sh : s ≤ 1) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (zu : z ≤ 0.024)
    (test : ∀ e, budget e → normCut s * blend u z (rationalGaussian s u e) <
      (1 + blendPower u) * (5000/3617 * envCut (u^2) 25) * bandReserve z) :
    quarticTest s u z := by
  obtain ⟨e,b,m⟩ := seeds_joint s hu
  have t := test e b
  rw [m] at t
  have a := min_nonnegative s z hu
  have g : 0 ≤ gaussianFactor s := by unfold gaussianFactor; positivity
  have r : 0 ≤ bandReserve z := by unfold bandReserve; nlinarith
  have p : 0 < 1 + blendPower u := by unfold blendPower; positivity
  have v := min_blend s u z
  have c := mul_le_mul_of_nonneg_right (normCut_le sl sh)
    ((mul_nonneg p.le a).trans v)
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (env_global (sq_nonneg u))
      (show (0:ℝ) ≤ 5000/3617 by norm_num)) p.le) r
  have l := ((mul_le_mul_of_nonneg_left v g).trans c).trans_lt (t.trans_le d)
  unfold quarticTest
  apply lt_of_mul_lt_mul_left _ (mul_pos p (exp_pos (0.39285*u^2))).le
  have w : exp (0.39285*u^2)*exp ((2143/20000-1/2)*u^2) = 1 := by
    rw [← exp_add]; convert exp_zero using 2; ring
  calc
    _ = gaussianFactor s * ((1 + blendPower u) * bandMinimum s u z) := by
      linear_combination (1+blendPower u)*gaussianFactor s*bandMinimum s u z*w
    _ < _ := by convert l using 1; ring

end PlaneWave
