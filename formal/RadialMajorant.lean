import RadialFlux

noncomputable section
namespace PlaneWave
open MeasureTheory Real
set_option maxHeartbeats 3000000
variable {d : ℕ}

def weightedTerm (d : ℕ) (s c r : ℝ) :=
  (d:ℝ)*r^(d-1)*exp (-c*radialDepth d r)*(s+radialDepth d r)

def weightedMoment (d : ℕ) (s c : ℝ) := ∫ r in (0:ℝ)..1, weightedTerm d s c r

theorem weighted_integrable (d : ℕ) (s c : ℝ) :
    IntervalIntegrable (weightedTerm d s c) volume 0 1 :=
  (show Continuous (weightedTerm d s c) by unfold weightedTerm radialDepth; fun_prop).intervalIntegrable _ _

theorem weighted_split (d : ℕ) (s c : ℝ) :
    weightedMoment d s c = s*massMoment d c 0 + massMoment d c 1 := by
  unfold weightedMoment massMoment
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((mass_term_integrable d c 0).const_mul s) (mass_term_integrable d c 1)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp [weightedTerm,massTerm]
  ring

/- A primitive on the unit radius interval bounds a whole subtracted term.
The derivative has a nonnegative remainder which vanishes at the outer sphere. -/
theorem weighted_upper (hd : 3 ≤ d) {s c p : ℝ} (hs : 0 ≤ s)
    (hp : 0 < p) (he : p = 1+c-2*(1/(d:ℝ))) :
    weightedMoment d s c ≤ (s*p+1)/p^2 := by
  let A := fun r => 1+p*(s+radialDepth d r)
  let F := fun r : ℝ => r^(d-2)*exp (-c*radialDepth d r)*A r
  let R := fun r : ℝ => ((d:ℝ)-2)*r^(d-3)*(1-r^2)*exp (-c*radialDepth d r)*A r
  have h (r : ℝ) : HasDerivAt F (p^2 * weightedTerm d s c r + R r) r := by
    have u := radial_depth_deriv d r
    convert (((hasDerivAt_id' r).fun_pow (d-2)).fun_mul (u.const_mul (-c)).exp).fun_mul
      (((u.const_add s).const_mul p).const_add 1) using 1
    have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have e : r^(d-1) = r^(d-3)*r^2 := by rw [← pow_add,show d-3+2=d-1 by omega]
    have k : r^(d-2) = r^(d-3)*r := by rw [← pow_succ,show d-3+1=d-2 by omega]
    dsimp [R,A,weightedTerm]
    rw [Nat.cast_sub (show 2 ≤ d by omega), show d-2-1=d-3 by omega,e,k,he]
    push_cast
    field_simp
    ring
  have i := (weighted_integrable d s c).const_mul (p^2)
  have j := (show Continuous R by unfold R A radialDepth; fun_prop).intervalIntegrable
    (μ:=volume) 0 1
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun r _ => h r) (i.add j)
  rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul] at k
  have b : F 1 - F 0 = s*p+1 := by
    simp [F,A,radialDepth,zero_pow (show d-2 ≠ 0 by omega)]
    ring
  have m : 0 ≤ ∫ r in (0:ℝ)..1, R r := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro r hr
    have w : 0 ≤ (d:ℝ)-2 := by
      have : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have g : 0 ≤ 1-r^2 := by nlinarith [hr.1,hr.2]
    have t := radial_depth_nonneg d hr
    have v := hr.1
    unfold R A
    positivity
  rw [b] at k
  rw [le_div_iff₀ (by positivity),mul_comm]
  unfold weightedMoment
  exact (le_add_of_nonneg_right m).trans_eq k
end PlaneWave
