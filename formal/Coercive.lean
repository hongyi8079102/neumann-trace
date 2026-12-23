import Base
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
namespace Coercive
open Real
set_option maxHeartbeats 1500000

def Y (j : ℝ) := j^2*(31/20)
def weight (j : ℝ) := 2 * sin (π*j*(12/25))^2/(π^2*j^2*(12/25))
-- Use the first (stronger) Hilbert–Schmidt estimate in the article.
def loss (j : ℝ) :=
  weight j * √(√(Y j)*exp (-Y j)/(16*√π*(3/20)))

theorem weight_le {j : ℝ} (hj : 0 < j) :
    weight j ≤ 25/(54*j^2) := by
  unfold weight
  have hp := pi_gt_three
  have p2 : (3:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) hp.le _
  have b := sq_le_sq.mpr (show |sin (π*j*(12/25))| ≤ |(1:ℝ)| by
    simpa using abs_sin_le_one (π*j*(12/25)))
  have pp := pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg j),
    mul_le_mul_of_nonneg_right p2 (sq_nonneg j)]

theorem estimates {j L h : ℝ} (hj : 0 < j) (hL : 0 < L)
    (he : L ≤ exp (Y j)) (hp : 0 ≤ h) (hs : 5*j/4 ≤ 4*L*h^2) :
    loss j ≤ 25/(54*j^2)*h := by
  have r : √(Y j) ≤ 5*j/4 := by
    rw [sqrt_le_iff]
    unfold Y
    exact ⟨by positivity,by nlinarith only [sq_nonneg j]⟩
  have hπ : (5:ℝ)/3 ≤ √π := by
    rw [le_sqrt (by norm_num) pi_pos.le]
    nlinarith only [pi_gt_three]
  have e : exp (-Y j) ≤ 1/L := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le hL he
  have hr : √(√(Y j)*exp (-Y j)/(16*√π*(3/20))) ≤ h := by
    rw [sqrt_le_iff]
    refine ⟨hp, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul r e (exp_pos _).le (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith only [hs,mul_le_mul_of_nonneg_right hπ (mul_nonneg (sq_nonneg h) hL.le)]
  exact mul_le_mul (weight_le hj) hr (by positivity) (by positivity)

theorem three_modes :
    (33:ℝ)/100 < 12/25 - (loss 1 + loss 2 + loss 3) := by
  have a : 4 ≤ exp (Y 1) := by
    apply le_trans _ (sum_le_exp_of_nonneg (show 0 ≤ Y 1 by unfold Y; norm_num) 4)
    norm_num [Y,Finset.sum_range_succ,Nat.factorial]
  have b : 64 ≤ exp (Y 2) := by
    have p := pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) a 3
    rw [← exp_nat_mul] at p
    norm_num at p
    exact p.trans (exp_le_exp.mpr (by unfold Y; norm_num))
  have c := b.trans (exp_le_exp.mpr (show Y 2 ≤ Y 3 by unfold Y; norm_num))
  have i := estimates (h:=28/100) (by norm_num) (by norm_num) a (by norm_num) (by norm_num)
  have k := estimates (h:=1/10) (by norm_num) (by norm_num) b (by norm_num) (by norm_num)
  have l := estimates (h:=1/8) (by norm_num) (by norm_num) c (by norm_num) (by norm_num)
  linarith only [i,k,l]
end Coercive
