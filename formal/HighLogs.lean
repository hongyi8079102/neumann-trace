import Cells

noncomputable section
namespace PlaneWave
open Real Set
set_option maxHeartbeats 2500000

theorem flux_nonnegative {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (der : ∀ t ∈ Icc (0:ℝ) x, HasDerivAt f (g t) t)
    (pos : ∀ t ∈ Icc (0:ℝ) x, 0 ≤ g t) : f 0 ≤ f x := by
  rcases hx.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  have a := (eq_div_iff (sub_pos.mpr h).ne').mp e
  exact sub_nonneg.mp (a ▸ mul_nonneg (pos t (Ioo_subset_Icc_self ht)) (sub_pos.mpr h).le)

theorem log_pos_cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3 := by
  let f := fun t => t-t^2/2+t^3/3-log (1+t)
  have e : f 0 ≤ f x := by
    apply flux_nonnegative (g:=fun t => t^3/(1+t)) hx
    · intro t ht
      have a := hasDerivAt_id' t
      have p : 0 < 1+t := by linarith [ht.1]
      convert ((a.sub ((a.fun_pow 2).div_const 2)).add
        ((a.fun_pow 3).div_const 3)).sub ((a.const_add 1).log p.ne') using 1
      norm_num
      field_simp
      ring
    · intro t ht
      have := ht.1
      positivity
  simpa [f,sub_nonneg] using e

theorem log_neg_quartic {x : ℝ} (hx : 0 ≤ x) (hi : x < 1) :
    log (1-x) ≤ -x-x^2/2-x^3/3-x^4/4 := by
  let f := fun t => -t-t^2/2-t^3/3-t^4/4-log (1-t)
  have e : f 0 ≤ f x := by
    apply flux_nonnegative (g:=fun t => t^4/(1-t)) hx
    · intro t ht
      have a := hasDerivAt_id' t
      have p := sub_pos.mpr (ht.2.trans_lt hi)
      convert (((a.neg.sub ((a.fun_pow 2).div_const 2)).sub
        ((a.fun_pow 3).div_const 3)).sub ((a.fun_pow 4).div_const 4)).sub
        ((a.const_sub 1).log p.ne') using 1
      norm_num
      field_simp
      ring
    · intro t ht
      exact div_nonneg (by positivity) (sub_nonneg.mpr (ht.2.trans hi.le))
  simpa [f,sub_nonneg] using e

theorem density_peak {z : ℝ} (hz : 0 < z) (hi : z ≤ 1/40) :
    Bands.F z 3 ≤ 9/4*z + 12/5*z^2 := by
  have a := log_neg_quartic (show 0 ≤ 3*z by positivity) (by linarith)
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 1-3*z by linarith)
  unfold Bands.F
  rw [div_mul_eq_mul_div]
  have t : (1-3*z)*log (1-z*3)/(2*z) ≤ 9/4*z + 12/5*z^2 - 3/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm z 3]
    have c := mul_le_mul_of_nonneg_right hi (show 0 ≤ z^3 by positivity)
    have d := mul_le_mul_of_nonneg_right hi (show 0 ≤ z^4 by positivity)
    linarith only [b,c,d,show 0 < z^3 by positivity]
  linarith only [t]
end PlaneWave
