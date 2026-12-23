import ModeFactor
noncomputable section
namespace GlobalDual
open Real PlaneWave Coercive
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem exp_at : 0.4607037809989 ≤ exp (-(31/40)) ∧ exp (-(31/40)) ≤ 0.4607037809990 := by
  refine ⟨le_trans ?_ (trunc_odd 8 (by norm_num)),(trunc_even 8 (by norm_num)).trans ?_⟩ <;>
    norm_num [truncExp,Finset.sum_range_succ,Nat.factorial]

theorem sine_formula (x : ℝ) : 2*sin x^2 = 1-cos (2*x) := by
  rw [cos_two_mul']
  linarith [sin_sq_add_cos_sq x]

theorem factor1 : |factor 1 - 775977920246/10^14| ≤ 5/10^11 := by
  have k := cos_at (j:=1) (l:=0.99211470131) (u:=0.99211470132) (by norm_num) (by norm_num)
    (by norm_num [cosine,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [cosine,Finset.sum_range_succ,Nat.factorial])
  have h := sine_formula (π*1*(12/25))
  rw [show 2*(π*1*(12/25)) = π - π*1/25 by ring,cos_pi_sub] at h
  have e : exp (-(Y 1/2)) = exp (-(31/40))^1 := by
    rw [← exp_nat_mul]
    norm_num [Y]
  refine factor_bound (s:=1.99211470131) (t:=1.99211470132) (l:=0.46070378099) (u:=0.46070378100)
    (a:=6.24145406972) (b:=6.24145406973) (by norm_num) (by linarith [k.1,k.2])
    (by linarith [k.1,k.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [Y]) (by norm_num [Y]) (by norm_num) (by norm_num) (by norm_num)
  · rw [e]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_at.1 _)
  · rw [e]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_at.2 _).trans (by norm_num)

theorem factor2 : |factor 2 - 149579766/10^14| ≤ 5/10^11 := by
  have k := cos_at (j:=2) (l:=0.96858316112) (u:=0.96858316113) (by norm_num) (by norm_num)
    (by norm_num [cosine,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [cosine,Finset.sum_range_succ,Nat.factorial])
  have h := sine_formula (π*2*(12/25))
  rw [show 2*(π*2*(12/25)) = 2*π - π*2/25 by ring,cos_two_pi_sub] at h
  have e : exp (-(Y 2/2)) = exp (-(31/40))^4 := by
    rw [← exp_nat_mul]
    norm_num [Y]
  refine factor_bound (s:=0.03141683887) (t:=0.03141683888) (l:=0.04504920239) (u:=0.04504920240)
    (a:=12.48290813945) (b:=12.48290813946) (by norm_num) (by linarith [k.1,k.2])
    (by linarith [k.1,k.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [Y]) (by norm_num [Y]) (by norm_num) (by norm_num) (by norm_num)
  · rw [e]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_at.1 _)
  · rw [e]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_at.2 _).trans (by norm_num)

theorem factor3 : |factor 3 - 56500525/10^14| ≤ 5/10^11 := by
  have k := cos_at (j:=3) (l:=0.92977648588) (u:=0.92977648589) (by norm_num) (by norm_num)
    (by norm_num [cosine,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [cosine,Finset.sum_range_succ,Nat.factorial])
  have h := sine_formula (π*3*(12/25))
  rw [show 2*(π*3*(12/25)) = 2*π - π*3/25 + π by ring,cos_add_pi,cos_two_pi_sub] at h
  have e : exp (-(Y 3/2)) = exp (-(31/40))^9 := by
    rw [← exp_nat_mul]
    norm_num [Y]
  refine factor_bound (s:=1.92977648588) (t:=1.92977648589) (l:=0.00093496636) (u:=0.00093496637)
    (a:=18.72436220918) (b:=18.72436220919) (by norm_num) (by linarith [k.1,k.2])
    (by linarith [k.1,k.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [Y]) (by norm_num [Y]) (by norm_num) (by norm_num) (by norm_num)
  · rw [e]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_at.1 _)
  · rw [e]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_at.2 _).trans (by norm_num)

end GlobalDual
