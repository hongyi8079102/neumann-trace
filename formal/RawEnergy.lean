import Freeze
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Coercive Filter Topology
set_option maxHeartbeats 2100000
variable {d : ℕ}

theorem heat_prefactor (d : ℕ) {a : ℝ} (ha : 0 < a) :
    covScale d * (π/a)^((d:ℝ)/2) = ballVol d * ((1/(4*a))/π)^((d:ℝ)/2) := by
  have e : ((2*π)^2)^((d:ℝ)/2) = (2*π)^d := by
    rw [← rpow_natCast_mul (by positivity),Nat.cast_ofNat,show 2*((d:ℝ)/2) = d by ring,rpow_natCast]
  unfold covScale
  rw [← e,div_mul_eq_mul_div, mul_div_assoc,← div_rpow (by positivity) (by positivity),
    show π/a/(2*π)^2 = 1/(4*a)/π by field_simp;ring]

theorem raw_modes [NeZero d] (z : EP d) :
    modeSum z = ∑ j ∈ Finset.range 3, stripeWeight j * ballVol d * rawMode (Y ((j:ℝ)+1)) z := by
  unfold modeSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have p : 0 < rate d j := rate_positive j
  have w : shellRate d (Y ((j:ℝ)+1)) = 1/(4*rate d j) := by
    have a := dim_pos d
    have b : 0 < Y ((j:ℝ)+1) := by unfold Y;positivity
    unfold shellRate rate
    field_simp
    ring
  unfold rawMode gPair gaussD
  rw [w,show -(1/(4*rate d j)*‖z.1-z.2‖^2) = -‖z.1-z.2‖^2/(4*rate d j) by ring]
  linear_combination stripeWeight j * clipK z * exp (-‖z.1-z.2‖^2/(4*rate d j)) * heat_prefactor d p

def weightedCost (g : E d → ℝ) (j : ℝ) :=
  Coercive.weight j * ballVol d * pairCost g (rawMode (Y j))

theorem density_split [NeZero d] {g : E d → ℝ} (c : Continuous g) :
    densityModes g = weightedCost g 1 + weightedCost g 2 + weightedCost g 3 := by
  have a (j : ℕ) : Integrable (fun z : EP d =>
      stripeWeight j * ballVol d * rawMode (Y ((j:ℝ)+1)) z * (g z.1 * g z.2))
      ((freqVol d).prod (freqVol d)) := by
    have h := raw_cont d (Y ((j:ℝ)+1))
    apply pair_int
    fun_prop
  unfold densityModes
  simp_rw [raw_modes,Finset.sum_mul]
  rw [integral_finset_sum _ (fun j _ => a j)]
  have h (j : ℕ) : (∫ z, stripeWeight j * ballVol d * rawMode (Y ((j:ℝ)+1)) z *
      (g z.1 * g z.2) ∂(freqVol d).prod (freqVol d)) = weightedCost g ((j:ℝ)+1) := by
    unfold weightedCost pairCost stripeWeight
    simp only [← integral_const_mul,mul_assoc]
  simp_rw [h]
  norm_num [Finset.sum_range_succ]

theorem density_positive [NeZero d] {g : E d → ℝ} (p : ∀ x, 0 ≤ g x) :
    0 ≤ densityModes g := by
  apply integral_nonneg
  intro z
  apply mul_nonneg _ (mul_nonneg (p _) (p _))
  rw [raw_modes]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (mul_nonneg (stripe_nonneg _) measureReal_nonneg)
  apply mul_nonneg (zero_le_one.trans (clipped_one z))
  have u := dim_pos d
  exact gp_nonneg (show 0 < shellRate d (Y ((j:ℝ)+1)) by unfold shellRate Y;positivity) z

end PlaneWave
