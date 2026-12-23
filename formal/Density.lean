import HighLogs

noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 2600000

def densityLoss (z q : ℝ) :=
  z*(q-3)^2/4 + z^2*(q-3)^2*(2*q+3)/12

def densityPoly (z q : ℝ) :=
  1 - densityLoss z q + densityLoss z q ^ 2 / 2

def sectionDensity (d : ℕ) (q : ℝ) :=
  (max (1-1/(d:ℝ)*q) 0) ^ (((d:ℝ)-3)/2)

theorem section_density_bound {d : ℕ} (hd : 42 ≤ d) (q : ℝ) :
    sectionDensity d q ≤ exp (Bands.F (1/d) 3) * exp (-(q/2)) *
      exp (-densityLoss (1/d) q) := by
  let z := 1/(d:ℝ)
  have dp : 42 ≤ (d:ℝ) := by exact_mod_cast hd
  have p : 0 < (d:ℝ) := by linarith
  have hz : 0 < z := by unfold z; positivity
  have r : z*3 < 1 := by unfold z; rw [div_mul_eq_mul_div,div_lt_iff₀ p]; linarith
  unfold sectionDensity
  by_cases h : z*q < 1
  · rw [max_eq_left (sub_pos.mpr h).le,rpow_def_of_pos (sub_pos.mpr h),← exp_add,← exp_add,
      exp_le_exp,show ((d:ℝ)-3)/2 = (1-3*z)/(2*z) by unfold z; field_simp]
    have k := Bands.peak hz r h
    unfold Bands.F at k ⊢
    unfold densityLoss
    dsimp [z] at k ⊢
    linarith only [k]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),
      Real.zero_rpow (by linarith : ((d:ℝ)-3)/2 ≠ 0)]
    positivity

theorem density_polynomial {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) :
    exp (-densityLoss z q) ≤ min 1 (densityPoly z q) := by
  have a : 0 ≤ densityLoss z q := by unfold densityLoss; positivity
  exact le_min (exp_le_one_iff.mpr (neg_nonpos.mpr a)) (Bands.exp2 a)

theorem density_expansion (z q : ℝ) :
    let D := q-3
    densityPoly z q =
      1 - D^2/4*z + (D^4/32-3*D^2/4-D^3/6)*z^2 +
      (3*D^4/16+D^5/24)*z^3+(9*D^4/32+D^5/8+D^6/72)*z^4 := by
  dsimp [densityPoly,densityLoss]
  rw [show 2*q+3=2*(q-3)+9 by ring]
  exact Bands.expansion (q-3) z
end PlaneWave
