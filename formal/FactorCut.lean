import GlobalEnvelope
import TailFraction

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


def normCut (s : ℝ) :=
  (expCut s 10 + 2*s^10/(10:ℕ).factorial)*0.7978846 / Mass.M s ^ 2

theorem normCut_le {s : ℝ} (hl : 0 ≤ s) (hr : s ≤ 1) :
    gaussianFactor s ≤ normCut s := by
  have a : exp s ≤ expCut s 10 + 2*s^10/(10:ℕ).factorial := by
    unfold expCut
    refine (Real.exp_bound' hl hr (n:=10) (by decide)).trans (add_le_add le_rfl ?_)
    norm_num [Nat.factorial]
    linarith only [show 0 ≤ s^10 by positivity]
  have b : √(2/π) ≤ 0.7978846 := by
    rw [sqrt_le_iff,div_le_iff₀ pi_pos]
    exact ⟨by norm_num,by linarith only [pi_gt_d20]⟩
  exact div_le_div_of_nonneg_right (mul_le_mul a b (sqrt_nonneg _) ((exp_pos _).le.trans a))
    (sq_nonneg _)

end PlaneWave
