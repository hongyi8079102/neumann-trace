import FromBlend
import PolarFour

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


def gapRow (s u : ℝ) (w : ℕ → ℝ) :=
  let h := (1+blendPower u)*(5000/3617 * envCut (u^2) 25)
  let b := normCut s
  quarticForm (h-b*((1+blendPower u)*w 0))
    (b*w 2/4-0.831*h)
    (-2.12*h-b*(w 4/32-3*w 2/4-w 3/6))
    (-b*(3*w 4/16+w 5/24)) (-b*(9*w 4/32+w 5/8+w 6/72))

theorem gap_identity (s u z : ℝ) (w : ℕ → ℝ) :
    gapRow s u w z (z^2) (z^3) (z^4) =
      (1+blendPower u)*(5000/3617 * envCut (u^2) 25)*bandReserve z -
      normCut s * blend u z w := by
  unfold gapRow quarticForm bandReserve blend bandQuartic
  ring

def rationalBand (l h s : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → ∀ e, budget e →
    fiveRows (l/1000) (h/1000) (gapRow s u (rationalGaussian s u e))

def rationalBands : Prop :=
  rationalBand 0 5 0.23304 ∧ rationalBand 5 13 0.23367 ∧
  rationalBand 13 21 0.23436 ∧ rationalBand 21 24 0.23493

theorem band_of_rows {l h s : ℝ} (hl : 0 ≤ l) (hh : h ≤ 24) (lt : l < h)
    (sl : 0 ≤ s) (sh : s ≤ 1) (test : rationalBand l h s) : bandCheck l h s := by
  intro z a b u hu _
  apply quartic_of_blend sl sh hu (by linarith) (by linarith)
  intro e he
  rw [← sub_pos,← gap_identity]
  exact five_pos (z:=z) (l:=l/1000) (h:=h/1000) (by linarith) (by linarith) (by linarith)
    (test u hu e he)

theorem scalar_of_rows (h : rationalBands) : scalarBands := by
  unfold scalarBands
  simp only [scalar_band_iff]
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨band_of_rows ?_ ?_ ?_ ?_ ?_ a,band_of_rows ?_ ?_ ?_ ?_ ?_ b,
    band_of_rows ?_ ?_ ?_ ?_ ?_ c,band_of_rows ?_ ?_ ?_ ?_ ?_ d⟩ <;> norm_num

theorem high_of_rows (h : rationalBands) : highChecks := by
  have g := scalar_of_rows h
  unfold scalarBands at g
  simp only [scalar_band_iff] at g
  exact high_of_bands g

end PlaneWave
