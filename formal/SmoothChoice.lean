import ScalarBands

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


def blendPower (u : ℝ) := (2*u/5)^12

def blend (u z : ℝ) (w : ℕ → ℝ) := bandQuartic w z + blendPower u * w 0

theorem min_blend (s u z : ℝ) :
    (1 + blendPower u)*bandMinimum s u z ≤ blend u z (gaussianMoment s u) := by
  have h : 0 ≤ blendPower u := by unfold blendPower; positivity
  unfold bandMinimum blend
  rw [add_mul,one_mul]
  exact add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left (min_le_left _ _) h)

theorem min_nonnegative (s z : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bandMinimum s u z := by
  have t : ∀ᵐ x ∂quadrant, 0 ≤ gaussianTerm s u 0 x := by
    rw [quadrant,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with x hx
    have i : 0 < x.1 := hx.1
    have j : 0 < x.2 := hx.2
    have a := (band_weight_bound j).1
    have b := (band_weight_bound (show 0 < x.2+2*u*x.1 by positivity)).1
    unfold gaussianTerm gaussianWeight
    positivity
  apply le_min (integral_nonneg_of_ae t)
  rw [← (quartic_integral s z hu).2]
  apply integral_nonneg_of_ae
  filter_upwards [t] with x hx
  apply mul_nonneg hx
  unfold densityPoly
  nlinarith [sq_nonneg (densityLoss z (sectionQ u x.1 x.2) - 1)]

end PlaneWave
