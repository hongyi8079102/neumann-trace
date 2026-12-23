import NoiseWindow
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {d n : ℕ}

def heatTime (n : ℕ) := 1/(2*((n:ℝ)^2)^2)
def noiseLoss (d n : ℕ) :=
  (1+1/(n:ℝ))^d * (π^((d:ℝ)/2)/noiseMass d n)^2

theorem noiseLoss_limit (d : ℕ) : Tendsto (noiseLoss d) atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have g : 0 < π^((d:ℝ)/2) := by positivity
  have r := (tendsto_const_nhds (x:=π^((d:ℝ)/2))).div (noise_limit d) g.ne'
  unfold noiseLoss
  simpa [noiseLoss,div_self g.ne'] using
    (((tendsto_const_nhds (x:=(1:ℝ))).add t).pow d).mul (r.pow 2)

theorem blur_product (u v : ℝ) (x p q : E d) :
    damp 1 (v • x-u • p) * damp 1 (v • x-u • q) =
      exp (-(u^2*‖p-q‖^2)/2) * damp 2 (v • x - (u/2) • (p+q)) := by
  unfold damp
  rw [← exp_add,← exp_add]
  congr 1
  have e := parallelogram_law_with_norm ℝ (v • x-u • p) (v • x-u • q)
  rw [show v • x-u • p+(v • x-u • q) = (2:ℝ) • (v • x - (u/2) • (p+q)) by module,
    show v • x-u • p-(v • x-u • q) = -u • (p-q) by module] at e
  simp only [norm_smul, Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_neg] at e
  have a := sq_abs u
  nlinarith only [e, congrArg (fun z => z*‖p-q‖^2) a]

theorem gauss_factor (d : ℕ) {u : ℝ} (hu : 0 < u) :
    (π/(1/(2*u^2)))^((d:ℝ)/2) * (π^((d:ℝ)/2))^2 =
    (2*π)^d * u^d * (π/2)^((d:ℝ)/2) := by
  have e (x : ℝ) (p : 0 < x) : (x^2)^((d:ℝ)/2) = x^d := by
    rw [← Real.rpow_natCast_mul p.le, Nat.cast_ofNat,show 2*((d:ℝ)/2) = d by ring,
      Real.rpow_natCast]
  rw [← e (2*π) (by positivity),← e u hu, sq (π^((d:ℝ)/2))]
  repeat rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem noise_factor (d : ℕ) (hn : 0 < n) (hm : 0 < noiseMass d n) :
    ballVol d * ((stretch n^d / noiseMass d n)^2 *
      ((stretch n^d)⁻¹ * (π/2)^((d:ℝ)/2))) =
    noiseLoss d n * covScale d * (π/heatTime n)^((d:ℝ)/2) := by
  have u : 0 < (n:ℝ) := by positivity
  have a := stretch_pos hn
  have e : stretch n = (1+1/(n:ℝ))*(n:ℝ)^2 := by unfold stretch;field_simp;ring
  have g := gauss_factor d (sq_pos_of_pos u)
  unfold noiseLoss covScale heatTime
  calc
    _ = (1+1/(n:ℝ))^d * ballVol d / ((noiseMass d n)^2 * (2*π)^d) *
        ((2*π)^d * ((n:ℝ)^2)^d * (π/2)^((d:ℝ)/2)) := by
      rw [e,mul_pow]
      field_simp
      ring
    _ = _ := by rw [← g];ring

theorem blur_overlap (hn : 0 < n) (hm : 0 < noiseMass d n) (p q : E d) :
    ballVol d * (∫ x, blurDensity n p x * blurDensity n q x ∂freqVol d) ≤
    noiseLoss d n * covScale d * ((π/heatTime n)^((d:ℝ)/2) *
      exp (-‖p-q‖^2/(4*heatTime n))) := by
  haveI := freq_finite d
  let v := stretch n
  let u := (n:ℝ)^2
  let L := v^d / noiseMass d n
  let z := (u/2) • (p+q)
  let F := fun x : E d => damp 2 (v • x - z)
  let a := exp (-(u^2*‖p-q‖^2)/2)
  have hv : 0 < v := stretch_pos hn
  have ha : 0 < a := exp_pos _
  have eq : (∫ x, F x) = (v^d)⁻¹ * (π/2)^((d:ℝ)/2) := by
    unfold F
    rw [scale_shift _ hv,damp_mass (by norm_num : (0:ℝ)<2)]
  have i : Integrable F := by
    by_contra h
    rw [integral_undef h] at eq
    exact (ne_of_lt (show 0 < (v^d)⁻¹ * (π/2)^((d:ℝ)/2) by positivity)) eq
  have j : Integrable (fun x => blurDensity n p x * blurDensity n q x) (freqVol d) := by
    apply Integrable.of_bound (C:=L*L)
    · unfold blurDensity noiseCut damp
      fun_prop
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (blur_range hn hm _ _).1,
      abs_of_nonneg (blur_range hn hm _ _).1]
    exact mul_le_mul (blur_range hn hm _ _).2 (blur_range hn hm _ _).2
      (blur_range hn hm _ _).1 (by unfold L;positivity)
  have b : 0 ≤ ballVol d := measureReal_nonneg
  calc
    _ ≤ ballVol d * (∫ x, (L^2*a)*F x ∂freqVol d) := by
      apply mul_le_mul_of_nonneg_left _ b
      apply integral_mono j (i.restrict.const_mul _)
      intro x
      change (L * noiseCut n (v • x-u • p)) * (L * noiseCut n (v • x-u • q)) ≤ L^2*a*F x
      rw [mul_mul_mul_comm,← sq,mul_assoc]
      change _ ≤ L^2 * (exp (-(u^2*‖p-q‖^2)/2) * damp 2 (v • x - (u/2) • (p+q)))
      rw [← blur_product]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (noiseCut_range n _).2.1
        (noiseCut_range n _).2.1 (noiseCut_range n _).1 (exp_pos _).le) (sq_nonneg _)
    _ ≤ ballVol d * ((L^2*a) * ((v^d)⁻¹ * (π/2)^((d:ℝ)/2))) := by
      rw [integral_const_mul,← eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral i (Eventually.of_forall fun _ => (exp_pos _).le))
        (by positivity)) b
    _ = _ := by
      have e : exp (-‖p-q‖^2/(4*heatTime n)) = a := by
        unfold heatTime a u
        congr 1
        field_simp
        ring
      rw [e,← mul_assoc (noiseLoss _ _ * _),← noise_factor d hn hm]
      unfold L v
      ring

end PlaneWave
