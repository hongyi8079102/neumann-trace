import TaylorSums

/- Positivity of the lower normalization sum, uniform in all forty dimensions. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory Metric
set_option maxHeartbeats 2800000

theorem factorial_tail (k : ℕ) (hk : 76 ≤ k) :
    (17:ℝ)^k / k.factorial < 1 / 2^34 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have p : (17:ℝ) ≤ k+1 := by exact_mod_cast (show 17 ≤ k+1 by omega)
    refine lt_of_le_of_lt ?_ ih
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have z : 0 < (k.factorial:ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) z]
    linarith only [mul_le_mul_of_nonneg_left p (show 0 ≤ (17:ℝ)^k * k.factorial by positivity)]

theorem trunc_positive {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 17) (n : ℕ) (hn : 37 ≤ n) :
    0 < truncExp (2*n+1) x := by
  have k : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have e : exp x ≤ 2^34 := by
    have q := pow_le_pow_left₀ (exp_pos _).le k 34
    rw [← exp_nat_mul] at q
    exact (exp_le_exp.mpr (by norm_num; exact hi)).trans q
  have p := trunc_even (n+1) lo
  rw [exp_neg,← one_div] at p
  have b := (one_div_le_one_div_of_le (exp_pos x) e).trans p
  have r := (div_le_div_of_nonneg_right (pow_le_pow_left₀ lo hi (2*(n+1)))
    (by positivity : 0 ≤ (((2*(n+1)).factorial):ℝ))).trans_lt (factorial_tail _ (by omega))
  unfold truncExp at b ⊢
  have v := r.trans_le b
  rw [Finset.sum_range_succ, (even_two_mul (n+1)).neg_pow,
    show 2*(n+1) = 2*n+1+1 by omega] at v
  exact pos_of_lt_add_left v

theorem lower_positive {d : ℕ} [NeZero d] (lo : 2 ≤ d) (hi : d ≤ 41) :
    0 < lowerSum d (d+35) := by
  let n := 2*(d+35)+1
  let f := fun x : E d => (offset d+level x)*truncExp n (decay d*level x)
  have dp := dim_pos d
  have k : decay d * (d/2) ≤ 17 := by
    have h : (d:ℝ) ≤ 41 := by exact_mod_cast hi
    unfold decay
    split <;> field_simp <;> linarith
  have p (x : E d) (hx : x ∈ ball 0 1) : 0 < f x := by
    have a := (level_pos x).mpr (by simpa using hx)
    have b : 0 < decay d := by unfold decay; split <;> positivity
    have c : level x ≤ d/2 := by
      unfold level
      exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg ‖x‖])
    have u : 0 < offset d := by unfold offset; split_ifs <;> positivity
    exact mul_pos (add_pos u a) (trunc_positive (mul_pos b a).le
      ((mul_le_mul_of_nonneg_left c b.le).trans k) _ (by omega))
  have t := trunc_continuous n
  have i : IntegrableOn f (ball 0 1) := on_bounded isBounded_ball (by unfold f level; fun_prop)
  have g : 0 ≤ᵐ[volume.restrict (ball (0:E d) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using (p x hx).le
  apply pos_of_mul_pos_right _ (ball_positive d).le
  rw [lower_sum_exact]
  apply (setIntegral_pos_iff_support_of_nonneg_ae g i).mpr
  exact lt_of_lt_of_le (measure_ball_pos volume (0:E d) zero_lt_one)
    (measure_mono (fun x hx => ⟨(p x hx).ne',hx⟩))
end PlaneWave
