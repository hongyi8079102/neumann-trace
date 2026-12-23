import Annulus
import Enclosure
import Tails

noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 2200000
variable {d : ℕ}

def comparison (d : ℕ) (y : ℝ) :=
  5000/3617 * (exp (-tau d*y)*Envelope.H (mix d) (beta d) (delta d) (tau d) y)

theorem scaled_bound (hd : 42 ≤ d) {h : E d} (hy : midY h < d) :
    scaledRatio h ≤ 9600*(midY h+2)^2*exp (-midY h/2) := by
  haveI : NeZero d := ⟨by omega⟩
  have p := ball_positive d
  have m := shell_mass hd
  have r := radius_lower hd
  have k := mul_le_mul r (pow_le_pow_left₀ (by positivity) m 2) (sq_nonneg _) (by positivity)
  have pos : 0 < (radius d)^d * (unitMass d)^2 :=
    lt_of_lt_of_le (by positivity) k
  unfold scaledRatio
  rw [div_le_iff₀ pos]
  refine (mul_le_mul_of_nonneg_left (mid_bound hd hy) p.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity))
  exact le_of_eq (by ring)

theorem exponential_tail {y : ℝ} (hy : 49 ≤ y) :
    9600*(y+2)^2*exp (-y/2) <
      5000/3617 * (exp (-(10715/100000)*y) *
        Envelope.H (213/1000) (4857/10000) (11/100) (10715/100000) y) := by
  have j : 13/4 ≤ exp (6/5) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he : (100000000:ℝ) ≤ exp ((1/2-10715/100000)*49) := by
    have p := pow_le_pow_left₀ (by norm_num) j 16
    rw [← exp_nat_mul] at p
    exact le_trans (by norm_num) (p.trans (exp_le_exp.mpr (by norm_num)))
  have q := Tails.quadratic hy (show (0:ℝ) ≤ 2 by norm_num) (by norm_num) (by norm_num) he
  have e := mul_lt_mul_of_pos_left (show 9600*(y+2)^2*exp (-(1/2-10715/100000)*y) <
      5000/3617*Envelope.H (213/1000) (4857/10000) (11/100) (10715/100000) y
      by linarith only [q,Tails.row2 hy]) (exp_pos (-(10715/100000)*y))
  rw [← mul_assoc, mul_comm (exp _) (9600*_ ^2), mul_assoc _ (exp _) (exp _), ← exp_add,
    show -(10715/100000)*y + -(1/2-10715/100000)*y = -y/2 by ring] at e
  linarith only [e]

theorem scaled_tail {h : E d} (lo : 49 ≤ midY h) (hi : midY h < d) :
    scaledRatio h < comparison d (midY h) := by
  have j : (49:ℝ) < d := lo.trans_lt hi
  have hd : 49 < d := by exact_mod_cast j
  refine (scaled_bound (by omega) hi).trans_lt ?_
  unfold comparison tau mix beta delta
  rw [if_neg (by omega : ¬d ≤ 32),if_neg (by omega : ¬d ≤ 41),
      if_neg (by omega : ¬d ≤ 32),if_neg (by omega : ¬d ≤ 41),
      if_neg (by omega : ¬d ≤ 32),if_neg (by omega : ¬d ≤ 41),
      if_neg (by omega : ¬d ≤ 32),if_neg (by omega : ¬d ≤ 41)]
  convert exponential_tail lo using 1 ; norm_num

theorem lens_tail (hd : 2 ≤ d) (ξ : E d) (hy : 49 ≤ radial (frequencyScale d) ξ) :
    lensRatio weight (ballVol d) ξ < 5000/3617 * envelope ξ := by
  haveI : NeZero d := ⟨by omega⟩
  rcases lt_or_ge ‖ξ‖ (2*radius d) with he|he
  · rw [ratio_scale]
    have k := scaled_tail ((shift_y ξ).symm ▸ hy : 49 ≤ midY (halfShift ξ)) (shift_inside ξ he)
    rw [shift_y] at k
    exact k
  rw [empty_lens ξ he]
  exact mul_pos (by norm_num) (envelope_pos ξ)
end PlaneWave
