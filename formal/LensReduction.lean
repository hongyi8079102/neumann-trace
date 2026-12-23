import CellFloor
import TaylorSums
import LensTail
import HeatBound

/- Explicit obligations for the lower bound. The finite test contains cap integrals.
The interval programs supply numerical evidence, not inhabitants of Covered. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 2100000
variable {d : ℕ}

def finiteTest (d : ℕ) [NeZero d] (l r : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ r ∧
  exp (tau d*l) * (upperSum d l (d+27) / ((radius d)^d * (lowerSum d (d+35))^2)) *
    exp ((tau d+decay d)*(r-l)) * (1+(r-l)/(2*(offset d+l)))^2 < 5000/3617 * floorH d l r

def finiteCertificate (d : ℕ) [NeZero d] : Prop :=
  0 < lowerSum d (d+35) ∧ Covered (finiteTest d) 0 d

def highComparison (d : ℕ) [NeZero d] : Prop :=
  ∀ y : ℝ, 0 ≤ y → y < d → y < 49 → scalarLens d y < comparison d y

theorem finite_cell [NeZero d] (hd : d ≤ 41) (p : 0 < lowerSum d (d+35))
    {l r v : ℝ} (a : l ≤ v) (c : v ≤ r) (k : finiteTest d l r) :
    scalarLens d v < comparison d v := by
  have e := finite_cover hd k.1 a (show v ≤ l+(r-l) by linarith)
  have i := finite_endpoint hd k.1 p (d+27)
  have j := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i (exp_pos (tau d*l)).le)
    (exp_pos ((tau d+decay d)*(r-l))).le) (sq_nonneg (1+(r-l)/(2*(offset d+l))))
  have h := (e.trans j).trans_lt (k.2.2.trans_le
    (mul_le_mul_of_nonneg_left (floor_valid d a c) (by norm_num)))
  unfold comparison
  rw [neg_mul,exp_neg,mul_left_comm,← div_eq_inv_mul,lt_div_iff₀ (exp_pos _),mul_comm]
  exact h

theorem finite_scalar [NeZero d] (hd : d ≤ 41) (cert : finiteCertificate d)
    {y : ℝ} (hy : 0 ≤ y) (hi : y ≤ d) : scalarLens d y < comparison d y := by
  obtain ⟨_,_,a,c,k⟩ := cover_elim cert.2 hy hi
  exact finite_cell hd cert.1 a c k

theorem lens_of_checks [NeZero d] (hd : 2 ≤ d)
    (finite : d ≤ 41 → finiteCertificate d) (high : 42 ≤ d → highComparison d) :
    LensEstimate d := by
  intro ξ hx
  let y := radial (frequencyScale d) ξ
  have a : 0 ≤ y := mul_nonneg (scale_pos d).le (sq_nonneg _)
  have c : y < d := (shift_y ξ).symm.trans_lt (shift_inside ξ hx)
  rcases le_or_gt 49 y with h|h
  · exact lens_tail hd ξ h
  rw [lens_radial]
  change scalarLens d y < comparison d y
  by_cases k : d ≤ 41
  · exact finite_scalar k (finite k) a c.le
  exact high (by omega) y a c h

def finiteChecks : Prop :=
  ∀ d : ℕ, ∀ [NeZero d], 2 ≤ d → d ≤ 41 → finiteCertificate d
def highChecks : Prop :=
  ∀ d : ℕ, ∀ [NeZero d], 42 ≤ d → highComparison d

theorem lower_bounds_of_checks (finite : finiteChecks) (high : highChecks) :
    CountingClaim ∧ 3617/5000 ≤ traceConstant := by
  have all (d : ℕ) (hd : 2 ≤ d) : LensEstimate d := by
    haveI : NeZero d := ⟨by omega⟩
    exact lens_of_checks hd (finite d hd) (high d)
  exact ⟨counting_of_lenses all,trace_lower_of_lenses all⟩
end PlaneWave
