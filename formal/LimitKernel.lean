import Remainder
import Schwarz

noncomputable section
namespace Upper
open Real MeasureTheory Coercive
set_option maxHeartbeats 1700000

def mode (j : ℝ) (z : Pair) :=
  weight j * (G (Y j) z * K (floorS z.1) (floorS z.2) (Y j))

def limitK := mode 1 + mode 2 + mode 3

theorem split_mode (j : ℝ) :
    mode j = fun z => weight j * ((good (Y j) + remK (Y j)) z) := by
  funext z
  unfold mode
  rw [decomp (floor_pos _) (floor_pos _),mul_add]
  rfl

theorem mode_cont (j : ℝ) : Continuous (mode j) := by
  rw [split_mode]
  exact continuous_const.mul ((good_cont _).add (rem_cont _))

theorem limit_cont : Continuous limitK :=
  ((mode_cont _).add (mode_cont _)).add (mode_cont _)

theorem limit_symm (z : Pair) : limitK z.swap = limitK z := by
  have e (j : ℝ) : mode j z.swap = mode j z := by
    simp only [mode,G,K,Prod.fst_swap,Prod.snd_swap,sub_sq_comm z.2 z.1]
    ring
  simp only [limitK,Pi.add_apply,e]

theorem mode_bound {f : ℝ → ℝ} (h : MemLp f 2 μ₁) {j : ℝ} (hj : 0 < j) :
    -(loss j * massSq f) ≤ form (mode j) f f := by
  have hy : 0 < Y j := by unfold Y; positivity
  have hf := h.integrable (by norm_num)
  have w : 0 ≤ weight j := by unfold weight; positivity
  rw [split_mode,form_scale,form_add (good_cont _) (rem_cont _) hf]
  unfold loss
  rw [mul_assoc,← mul_neg]
  exact mul_le_mul_of_nonneg_left ((form_lower (rem_cont _) h (rem_hs hy)).trans
    (le_add_of_nonneg_left (good_pos hy hf))) w

theorem coercivity {f : ℝ → ℝ} (h : MemLp f 2 μ₁) :
    33/100 * massSq f ≤ 12/25 * massSq f + form limitK f f := by
  have hf := h.integrable (by norm_num)
  have m : 0 ≤ massSq f := integral_nonneg fun _ => sq_nonneg _
  unfold limitK
  rw [form_add (k:=mode 1 + mode 2) ((mode_cont 1).add (mode_cont 2)) (mode_cont 3) hf,
    form_add (mode_cont 1) (mode_cont 2) hf]
  linarith only [mul_le_mul_of_nonneg_right three_modes.le m,
    mode_bound h (show (0:ℝ)<1 by norm_num),mode_bound h (show (0:ℝ)<2 by norm_num),
    mode_bound h (show (0:ℝ)<3 by norm_num)]
end Upper
