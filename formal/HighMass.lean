import RadialMajorant
import Mass
import Lower

noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 2800000
variable {d : ℕ} [NeZero d]

theorem slow_moment (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 ≤ s) :
    (s*Mass.D (1/d)+Mass.B (1/d))/Mass.H (1/d) ≤ weightedMoment d s (93/100) := by
  let x := massMoment d (93/100)
  let z := 1/(d:ℝ)
  have p : 0 ≤ x 4 := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro r hr
    have a := hr.1
    unfold massTerm
    positivity
  rw [weighted_split]
  refine Lower.mass_chain (x 0) (x 1) (x 2) (x 3) (x 4) (193/100) (186/100*z)
    z s (by norm_num) (by unfold z; positivity) hs p ?_ ?_ ?_ ?_
    (Mass.B z) (Mass.D z) (Mass.H z) rfl rfl rfl (Mass.hpos (by unfold z; positivity))
  all_goals unfold x z
  · have h := moment_flux (d:=d) (93/100) 0
    norm_num at h
    convert h using 1; ring
  · have h := moment_flux (d:=d) (93/100) 1
    norm_num at h
    convert h using 1 <;> ring
  · have h := moment_flux (d:=d) (93/100) 2
    norm_num at h
    convert h using 1 <;> ring
  · have h := moment_flux (d:=d) (93/100) 3
    norm_num at h
    convert h using 1 <;> ring

theorem constant_moment (d : ℕ) [NeZero d] (s : ℝ) :
    weightedMoment d s 0 = s+1/(1+2*(1/(d:ℝ))) := by
  have a := moment_flux (d:=d) 0 0
  have b := moment_flux (d:=d) 0 1
  norm_num at a b
  rw [weighted_split,a,mul_one]
  congr 1
  rw [eq_div_iff (by positivity),mul_comm]
  rw [a] at b
  simpa using b

theorem high_mass_identity (hd : 42 ≤ d) :
    unitMass d / ballVol d =
      weightedMoment d (offset d) (93/100) - weightedMoment d (offset d) (1418/100) +
      28/1000 * (weightedMoment d (offset d) 0 - weightedMoment d (offset d) (1325/100)) := by
  have i := weighted_integrable d (offset d)
  have b := ball_positive d
  rw [mass_integral,mul_comm (d:ℝ),mul_assoc,mul_div_cancel_left₀ _ b.ne']
  unfold weightedMoment
  rw [← intervalIntegral.integral_sub (i _) (i _),← intervalIntegral.integral_sub (i _) (i _),
    ← intervalIntegral.integral_const_mul (28/1000:ℝ),
    ← intervalIntegral.integral_add ((i _).sub (i _)) (((i _).sub (i _)).const_mul _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  have e : exp (-(1418/100)*radialDepth d r) =
      exp (-(93/100)*radialDepth d r)*exp (-(1325/100)*radialDepth d r) := by
    rw [← exp_add]; congr 1; ring
  simp only [weightedTerm,e,neg_zero,zero_mul,exp_zero,profile,if_neg (show ¬d ≤ 41 by omega)]
  unfold radialDepth
  norm_num
  ring

omit [NeZero d] in
theorem band_parameters (hd : 42 ≤ d) :
    23304/100000 ≤ offset d ∧ offset d ≤ 23493/100000 ∧ 1/(d:ℝ) ≤ 1/40 := by
  have r : (40:ℝ) ≤ d := by exact_mod_cast (show 40 ≤ d by omega)
  have z := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 40) r
  unfold offset
  rw [if_neg (by omega),if_neg (by omega)]
  split_ifs <;> exact ⟨by norm_num,by norm_num,z⟩

theorem high_mass (hd : 42 ≤ d) :
    0 < (1+308/1000*(1/(d:ℝ)))*Mass.M (offset d) ∧
    (1+308/1000*(1/(d:ℝ)))*Mass.M (offset d) ≤ unitMass d / ballVol d := by
  obtain ⟨lo,hi,z⟩ := band_parameters hd
  have hs : 0 ≤ offset d := by linarith
  have m : 0 < Mass.M (offset d) := by unfold Mass.M; linarith
  refine ⟨by positivity,(Mass.bound (by positivity) z lo hi).trans ?_⟩
  have a := weighted_upper (d:=d) (c:=1418/100) (p:=Mass.P (1/d))
    (by omega) hs (by unfold Mass.P; linarith) (by unfold Mass.P; ring)
  have b := weighted_upper (d:=d) (c:=1325/100) (p:=Mass.Q (1/d))
    (by omega) hs (by unfold Mass.Q; linarith) (by unfold Mass.Q; ring)
  rw [high_mass_identity hd,constant_moment]
  unfold Mass.estimate
  exact add_le_add (sub_le_sub (slow_moment d hs) a)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left b _) (by norm_num))
end PlaneWave
