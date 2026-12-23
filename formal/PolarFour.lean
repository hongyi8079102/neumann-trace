import ScalarBands

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


/-- Evaluation in the four nonconstant powers. -/
def quarticForm (a b c d e p q r t : ℝ) := a+b*p+c*q+d*r+e*t

def fiveRows (l h : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < F l (l^2) (l^3) (l^4) ∧
  0 < F ((3*l+h)/4) ((l^2+l*h)/2) ((l^3+3*l^2*h)/4) (l^3*h) ∧
  0 < F ((l+h)/2) ((l^2+4*l*h+h^2)/6) ((l^2*h+l*h^2)/2) (l^2*h^2) ∧
  0 < F ((l+3*h)/4) ((l*h+h^2)/2) ((3*l*h^2+h^3)/4) (l*h^3) ∧
  0 < F h (h^2) (h^3) (h^4)

theorem five_pos {l h z a b c d e : ℝ} (lt : l < h) (lo : l ≤ z) (hi : z ≤ h)
    (rows : fiveRows l h (quarticForm a b c d e)) :
    0 < quarticForm a b c d e z (z^2) (z^3) (z^4) := by
  let F := quarticForm a b c d e
  have id : (h-l)^4 * F z (z^2) (z^3) (z^4) =
      (h-z)^4 * F l (l^2) (l^3) (l^4) +
      4*(h-z)^3*(z-l) * F ((3*l+h)/4) ((l^2+l*h)/2) ((l^3+3*l^2*h)/4) (l^3*h) +
      6*(h-z)^2*(z-l)^2 * F ((l+h)/2) ((l^2+4*l*h+h^2)/6) ((l^2*h+l*h^2)/2) (l^2*h^2) +
      4*(h-z)*(z-l)^3 * F ((l+3*h)/4) ((l*h+h^2)/2) ((3*l*h^2+h^3)/4) (l*h^3) +
      (z-l)^4 * F h (h^2) (h^3) (h^4) := by unfold F quarticForm; ring
  change fiveRows l h F at rows
  obtain ⟨r0,r1,r2,r3,r4⟩ := rows
  rcases eq_or_lt_of_le lo with e|p
  · subst z; exact r0
  have i := sub_nonneg.mpr hi
  have j := sub_pos.mpr p
  apply pos_of_mul_pos_right _ (pow_nonneg (sub_nonneg.mpr lt.le) 4)
  change 0 < (h-l)^4 * F z (z^2) (z^3) (z^4)
  rw [id]
  positivity

end PlaneWave
