import RadialBall

/- A coarse lower bound only for the tail. No interval certificate enters. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real Metric Filter Set
set_option maxHeartbeats 2300000
variable {d : ℕ}

theorem high_offset (hd : 42 ≤ d) : 23/100 ≤ offset d ∧ offset d ≤ 1/4 := by
  unfold offset
  rw [if_neg (by omega : ¬d ≤ 32),if_neg (by omega : ¬d ≤ 41)]
  split_ifs <;> norm_num

theorem radius_lower (hd : 42 ≤ d) : 1/2 ≤ (radius d)^d := by
  haveI : NeZero d := ⟨by omega⟩
  have a := dim_pos d
  have r := radius_range d
  have o := high_offset hd
  have s : 0 < offset d := by linarith
  have k := pow_le_pow_left₀ (by positivity) (add_one_le_exp (2*offset d/d)) d
  rw [← exp_nat_mul,show (d:ℝ)*(2*offset d/d) = 2*offset d by field_simp,
      add_comm _ 1] at k
  have e : exp (2*offset d) ≤ 2 := by
    apply (exp_le_exp.mpr (show 2*offset d ≤ 1/2 by linarith)).trans
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have q := mul_le_mul_of_nonneg_left (k.trans e) (pow_nonneg (sq_nonneg (radius d)) d)
  rw [← mul_pow,radius_sq,one_pow] at q
  apply le_trans _ (pow_le_pow_left₀ (sq_nonneg _) (show (radius d)^2 ≤ radius d by
    nlinarith [r.1,r.2]) d)
  linarith only [q]

theorem window_nonneg (d : ℕ) (t : ℝ) : 0 ≤ window d t := by
  unfold window
  split
  · exact (profile_pos _ ‹_›).le
  · exact le_rfl

theorem window_bound (hd : 42 ≤ d) (t : ℝ) : window d t ≤ 11/10 := by
  unfold window profile
  rw [if_neg (by omega : ¬d ≤ 41)]
  split
  · have h : exp (-0.93*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have k : 1-exp (-13.25*t) ≤ 1 := sub_le_self _ (exp_pos _).le
    exact (mul_le_of_le_one_right (by positivity) k).trans (by linarith)
  · norm_num

theorem shell_point (hd : 42 ≤ d) {t : ℝ} (lo : 1/8 ≤ t) (hi : t ≤ 1) :
    3/40 ≤ (offset d + t)*window d t := by
  have a := (high_offset hd).1
  have k : 1/3 ≤ exp (-0.93*t) := by
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -0.93/4+1) (add_one_le_exp _) 4
    rw [← exp_nat_mul] at q
    refine le_trans (by norm_num) (q.trans (exp_le_exp.mpr ?_))
    norm_num; linarith
  have j : 3 ≤ exp (13.25*t) := by
    refine le_trans ?_ (exp_le_exp.mpr (show 13.25/8 ≤ 13.25*t by linarith))
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 3)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : 2/3 ≤ 1-exp (-13.25*t) := by
    rw [neg_mul,exp_neg]
    have q := one_div_le_one_div_of_le (by norm_num) j
    rw [one_div,one_div] at q
    linarith
  unfold window profile
  rw [if_pos (by linarith : 0 < t),if_neg (by omega : ¬d ≤ 41)]
  exact le_trans (by norm_num : (3:ℝ)/40 ≤ 7/20*(1/3*(2/3)))
    (mul_le_mul (by linarith) (mul_le_mul (by linarith) b (by norm_num) (by positivity))
      (by norm_num) (by linarith))

theorem unit_mass_integrable (d : ℕ) [NeZero d] :
    Integrable (fun x : E d => (offset d+level x)*unitWeight x) := by
  let f := fun x : E d => (offset d+level x)*profile d (level x)
  have c : Continuous f := by unfold f profile level; split_ifs <;> fun_prop
  have e (x : E d) : (offset d+level x)*unitWeight x = (ball (0:E d) 1).indicator f x := by
    by_cases h : ‖x‖ < 1 <;> simp [f,unitWeight,window,level_pos,indicator,mem_ball,h]
  simp_rw [e]
  exact (integrable_indicator_iff measurableSet_ball).mpr
    ((c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
end PlaneWave
