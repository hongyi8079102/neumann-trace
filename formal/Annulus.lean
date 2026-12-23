import Shell

noncomputable section
namespace PlaneWave
open MeasureTheory Real Metric Filter Set
set_option maxHeartbeats 1900000
variable {d : ℕ}

theorem shell_radii (hd : 42 ≤ d) :
    let a := 1/(d:ℝ)
    (1-a)^d ≤ 2/5 ∧ 3/4 ≤ (1-a/4)^d := by
  have h : 42 ≤ (d:ℝ) := by exact_mod_cast hd
  have j : 0 < (d:ℝ) := by linarith
  intro a
  have m : (d:ℝ)*a = 1 := by unfold a; field_simp
  have k : a ≤ 1 := (div_le_iff₀ j).mpr (by linarith)
  constructor
  · have u : 1-a ≤ exp (-a) := by linarith only [add_one_le_exp (-a)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr k) u d).trans ?_
    rw [← exp_nat_mul,mul_neg,m,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    have q := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at q
    linarith
  · rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(a/4)) d)
    linarith only [m]

theorem shell_mass (hd : 42 ≤ d) : ballVol d / 40 ≤ unitMass d := by
  haveI : NeZero d := ⟨by omega⟩
  have h : 42 ≤ (d:ℝ) := by exact_mod_cast hd
  have j := dim_pos d
  let a := 1/(d:ℝ)
  have m : (d:ℝ)*a = 1 := by unfold a; field_simp
  have k : a ≤ 1 := (div_le_iff₀ j).mpr (by linarith)
  have e : 0 < a := by unfold a; positivity
  let A := ball (0:E d) (1-a/4) \ ball 0 (1-a)
  have meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have i : Integrable (A.indicator (fun _ => (3:ℝ)/40)) :=
    (integrable_indicator_iff meas).mpr (integrableOn_const
      ((measure_mono (show A ⊆ ball (0:E d) (1-a/4) from fun _ hx => hx.1)).trans_lt (lt_top_iff_ne_top.mpr measure_ball_ne_top)).ne)
  have p : ∀ x : E d, A.indicator (fun _ => (3:ℝ)/40) x ≤ (offset d+level x)*unitWeight x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      simp only [A,mem_diff,mem_ball,dist_zero_right,not_lt] at hx
      have l : 1/8 ≤ level x := by
        have t : a/4 ≤ 1-‖x‖^2 := by nlinarith [norm_nonneg x,hx.1,show ‖x‖ < 1 by linarith [hx.1]]
        unfold level
        linarith only [mul_le_mul_of_nonneg_left t j.le,m]
      have r : level x ≤ 1 := by
        have t : 1-‖x‖^2 ≤ 2*a := by nlinarith [hx.2,sq_nonneg (1-‖x‖)]
        unfold level
        linarith only [mul_le_mul_of_nonneg_left t j.le,m]
      exact shell_point hd l r
    rw [indicator_of_notMem hx]
    by_cases hx' : 0 < level x
    · exact mul_nonneg (by linarith [(high_offset hd).1]) (window_nonneg _ _)
    simp [unitWeight,window,hx']
  have q := integral_mono i (unit_mass_integrable d) p
  rw [integral_indicator_const _ meas,smul_eq_mul] at q
  apply le_trans _ q
  unfold A
  rw [measureReal_diff (ball_subset_ball (by linarith)) measurableSet_ball measure_ball_ne_top,
      ball_volume (by linarith),ball_volume (by linarith)]
  obtain ⟨u,v⟩ := shell_radii hd
  have w := ball_positive d
  linarith only [w,mul_le_mul_of_nonneg_right u w.le,mul_le_mul_of_nonneg_right v w.le]
end PlaneWave
