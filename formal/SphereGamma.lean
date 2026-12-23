import RadialLimit
import Mathlib.MeasureTheory.Integral.Gamma

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Upper
set_option maxHeartbeats 2100000

theorem area_gamma (m : ℕ) [NeZero m] :
    (m:ℝ)*ballVol m * Gamma ((m:ℝ)/2) = 2 * π^((m:ℝ)/2) := by
  have p : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have e := integral_fun_norm_addHaar (volume : Measure (E m)) (fun r => exp (-r^2))
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,← mul_assoc] at e
  have g := integral_rpow_mul_exp_neg_rpow (by norm_num : (0:ℝ)<2)
    (show -1 < ((m-1:ℕ):ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) (m-1)])
  rw [Nat.cast_sub p,Nat.cast_one,sub_add_cancel] at g
  simp_rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub p, rpow_natCast,rpow_two] at g
  have f : (∫ x : E m, exp (-‖x‖^2)) = π^((m:ℝ)/2) := by
    simpa [damp] using (damp_mass (d:=m) zero_lt_one)
  rw [g,f] at e
  unfold ballVol
  linarith

def chordWeight (k L x : ℝ) := (max 0 (1-1/(2*L)*x))^k * gammaRay k 1 x

theorem chord_integral {k L : ℝ} (hk : 0 < k) (hL : 0 < L) :
    (∫ x in (0:ℝ)..2*L, chordWeight k L x) =
    angularFactor k (1/(2*L)) * Gamma (k+1) := by
  unfold angularFactor
  rw [div_mul_cancel₀ _ (by positivity : Gamma (k+1) ≠ 0),
    intervalIntegral.integral_of_le (by positivity)]
  change _ = ∫ x in Ioi (0:ℝ), chordWeight k L x
  have e : chordWeight k L = (Iic (2*L)).indicator (chordWeight k L) := by
    funext x
    by_cases h : x ≤ 2*L
    · exact (indicator_of_mem (mem_Iic.mpr h) _).symm
    rw [indicator_of_notMem (mt mem_Iic.mp h)]
    have a : 1-1/(2*L)*x ≤ 0 := by
      rw [div_mul_eq_mul_div,one_mul,sub_nonpos,le_div_iff₀ (by positivity)]
      linarith
    rw [chordWeight,max_eq_left a,Real.zero_rpow hk.ne',zero_mul]
  conv_rhs => rw [e,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]

theorem chord_power {m : ℕ} (hm : 3 ≤ m) {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ sin t) :
    let k := angularDegree (m+1)
    chordWeight k L (L*(1-cos t)) * (L*sin t) =
      ((L/2)^k * L) * (sin t^(m-1)*exp (-(L*(1-cos t)))) := by
  intro k
  have a : 0 ≤ L*(1-cos t) := mul_nonneg hL.le (sub_nonneg.mpr (cos_le_one _))
  have b : 1-1/(2*L)*(L*(1-cos t)) = (1+cos t)/2 := by field_simp;ring
  have c : 0 ≤ (1+cos t)/2 := by linarith [neg_one_le_cos t]
  have e : (1+cos t)/2*(L*(1-cos t)) = L/2*sin t^2 := by
    rw [show sin t^2 = 1-cos t^2 by linarith [sin_sq_add_cos_sq t]]; ring
  have u : 2*k = ((m-2:ℕ):ℝ) := by
    unfold k angularDegree
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast
    ring
  have w : (sin t ^ 2)^k * sin t = sin t^(m-1) := by
    rw [← rpow_two,← rpow_mul ht,u,rpow_natCast,← pow_succ,show m-2+1=m-1 by omega]
  unfold chordWeight gammaRay
  rw [b,max_eq_right c,← mul_assoc _ _ (exp _),← mul_rpow c a,e,mul_rpow (by positivity) (sq_nonneg _),
    one_mul,← w]
  ring

theorem angular_change {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L) :
    let k := angularDegree (m+1)
    ((L/2)^k * L) * (∫ t in Ioo (0:ℝ) π, sin t^(m-1)*exp (-(L*(1-cos t)))) =
      angularFactor k (1/(2*L)) * Gamma (k+1) := by
  intro k
  have hk : 0 < k := by
    unfold k angularDegree
    push_cast
    linarith [show (3:ℝ) ≤ m by exact_mod_cast hm]
  have h : Continuous (chordWeight k L) := by
    have e := continuous_rpow_const hk.le
    unfold chordWeight gammaRay
    fun_prop
  have d (t : ℝ) : HasDerivAt (fun t => L*(1-cos t)) (L*sin t) t := by
    simpa using (((hasDerivAt_cos t).const_sub 1).const_mul L)
  have p := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π)
    (fun t _ => d t) ((continuous_const.mul continuous_sin).continuousOn) h
  simp only [cos_zero,sub_self,mul_zero,cos_pi,show L*(1- -1) = 2*L by ring] at p
  rw [← chord_integral hk hL,← p,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pi_pos.le]
  intro t ht
  exact (chord_power hm hL (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)).symm

end PlaneWave
