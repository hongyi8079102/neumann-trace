import RadialBall

noncomputable section
namespace PlaneWave
open MeasureTheory Real
set_option maxHeartbeats 2800000
variable {d : ℕ}

def radialDepth (d : ℕ) (r : ℝ) := (d:ℝ)/2*(1-r^2)

def massTerm (d : ℕ) (c : ℝ) (j : ℕ) (r : ℝ) :=
  (d:ℝ)*r^(d-1)*exp (-c*radialDepth d r)*(radialDepth d r)^j

def massMoment (d : ℕ) (c : ℝ) (j : ℕ) := ∫ r in (0:ℝ)..1, massTerm d c j r

theorem radial_depth_nonneg (d : ℕ) {r : ℝ} (h : r ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ radialDepth d r :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (by nlinarith [h.1,h.2]))

theorem radial_depth_deriv (d : ℕ) (r : ℝ) :
    HasDerivAt (radialDepth d) (-(d:ℝ)*r) r := by
  convert (((hasDerivAt_id' r).fun_pow 2).const_sub 1).const_mul ((d:ℝ)/2) using 1
  norm_num
  ring

theorem mass_term_integrable (d : ℕ) (c : ℝ) (j : ℕ) :
    IntervalIntegrable (massTerm d c j) volume 0 1 :=
  (show Continuous (massTerm d c j) by unfold massTerm radialDepth; fun_prop).intervalIntegrable _ _

theorem moment_flux [NeZero d] (c : ℝ) (j : ℕ) :
    (1+c+2*j*(1/(d:ℝ)))*massMoment d c j =
    (0:ℝ)^j + j*massMoment d c (j-1) + (2*c*(1/(d:ℝ)))*massMoment d c (j+1) := by
  let F := fun r : ℝ => r^d * exp (-c*radialDepth d r) * radialDepth d r ^ j
  let f := massTerm d c
  let a := 1+c+2*j*(1/(d:ℝ))
  let b := 2*c*(1/(d:ℝ))
  have h (r : ℝ) : HasDerivAt F (a*f j r - j*f (j-1) r - b*f (j+1) r) r := by
    have u := radial_depth_deriv d r
    convert (((hasDerivAt_id' r).fun_pow d).fun_mul (u.const_mul (-c)).exp).fun_mul
      (u.fun_pow j) using 1
    have e : r^d = r^(d-1)*r := by rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))]
    dsimp [f,a,b,massTerm]
    rw [e, pow_succ (radialDepth d r) j]
    have dp := dim_pos d
    cases j with
    | zero => simp; unfold radialDepth; field_simp; ring
    | succ j =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ (radialDepth d r) j]
      unfold radialDepth
      field_simp
      ring
  have i := mass_term_integrable d c
  have h₁ := ((i j).const_mul a).sub ((i (j-1)).const_mul (j:ℝ))
  have h₂ := (i (j+1)).const_mul b
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun r _ => h r) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_sub ((i j).const_mul a) ((i (j-1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at k
  have e : F 1 - F 0 = (0:ℝ)^j := by simp [F,radialDepth,zero_pow (NeZero.ne d)]
  rw [e] at k
  unfold massMoment
  dsimp [f,a,b] at k
  linarith only [k]
end PlaneWave
