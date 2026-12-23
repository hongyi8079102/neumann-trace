import BandReduction
import MomentShift

/- The numerical inputs contain only the two scalar tests. In the high bands
the only special functions left are exp, sqrt and the complementary error function. -/
noncomputable section
namespace PlaneWave
open Real

def scalarBand (l r s : ℝ) : Prop :=
  ∀ z : ℝ, l ≤ 1000*z → 1000*z ≤ r → ∀ u : ℝ, 0 ≤ u → u ≤ 7 →
    gaussianFactor s * exp ((2143/20000-1/2)*u^2) *
      min (gaussianValue s u 0) (bandQuartic (gaussianValue s u) z) <
    5000/3617 * Envelope.H (213/1000) (4857/10000) (11/100) (2143/20000) (u^2) * bandReserve z

def scalarBands : Prop :=
  scalarBand 0 5 0.23304 ∧ scalarBand 5 13 0.23367 ∧
  scalarBand 13 21 0.23436 ∧ scalarBand 21 24 0.23493

theorem scalar_band_iff (l r s : ℝ) : scalarBand l r s ↔ bandCheck l r s := by
  unfold scalarBand bandCheck quarticTest bandMinimum
  refine forall_congr' fun z => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun u => forall_congr' fun hu => ?_
  rw [gaussian_value s hu]

theorem lower_bounds_of_scalar_bands
    (finite : ∀ d : ℕ, 3 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d)
    (bands : scalarBands) : CountingClaim ∧ 3617/5000 ≤ traceConstant := by
  unfold scalarBands at bands
  simp only [scalar_band_iff] at bands
  exact lower_bounds_of_certificates finite bands
end PlaneWave
