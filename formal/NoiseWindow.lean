import ModelTransfer

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter
open scoped Topology
set_option maxHeartbeats 2400000
variable {d : ℕ}

abbrev freqBall (d : ℕ) := Metric.ball (0 : E d) 1
abbrev freqVol (d : ℕ) : Measure (E d) := volume.restrict (freqBall d)

theorem freq_finite (d : ℕ) : IsFiniteMeasure (freqVol d) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem freq_ae (d : ℕ) : ∀ᵐ x ∂freqVol d, ‖x‖ < 1 := by
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=freqBall d) Metric.isOpen_ball.measurableSet] with x hx
  simpa [freqBall] using hx

def noiseCut (n : ℕ) (z : E d) :=
  min 1 (max 0 ((n:ℝ)-‖z‖)) * damp 1 z
def noiseMass (d n : ℕ) := ∫ z : E d, noiseCut n z
def stretch (n : ℕ) : ℝ := (n:ℝ)^2+n
def blurDensity (n : ℕ) (p x : E d) :=
  (stretch n)^d / noiseMass d n * noiseCut n (stretch n • x - (n:ℝ)^2 • p)
def smoothDensity (n : ℕ) (μ : Measure (E d)) (x : E d) :=
  ∫ p, blurDensity n p x ∂μ

theorem noiseCut_range (n : ℕ) (z : E d) :
    0 ≤ noiseCut n z ∧ noiseCut n z ≤ damp 1 z ∧ damp 1 z ≤ 1 := by
  have a : 0 ≤ damp 1 z := (exp_pos _).le
  refine ⟨mul_nonneg (le_min zero_le_one (le_max_left _ _)) a,?_,?_⟩
  · exact mul_le_of_le_one_left a (min_le_left _ _)
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

theorem damp_mass {a : ℝ} (ha : 0 < a) :
    (∫ z : E d, damp a z) = (π/a)^((d:ℝ)/2) := by
  simpa using damp_cos ha (0:E d)

theorem noise_limit (d : ℕ) :
    Tendsto (noiseMass d) atTop (𝓝 (π^((d:ℝ)/2))) := by
  have e : (∫ z : E d, damp 1 z) = π^((d:ℝ)/2) := by simp [damp_mass zero_lt_one]
  rw [← e]
  refine tendsto_integral_of_dominated_convergence (F:=fun n => noiseCut n) (damp 1)
    (fun n => by unfold noiseCut damp;fun_prop) (damp_int zero_lt_one) ?_ ?_
  · exact fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (noiseCut_range n x).1]
      exact (noiseCut_range n x).2.1
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1+‖x‖))] with n hn
    simp [noiseCut,min_eq_left (le_trans (show (1:ℝ) ≤ n-‖x‖ by linarith) (le_max_right 0 _))]

theorem scale_shift (f : E d → ℝ) {v : ℝ} (hv : 0 < v) (z : E d) :
    (∫ x, f (v • x-z)) = (v^d)⁻¹ * ∫ x, f x := by
  have h := (volume : Measure (E d)).integral_comp_smul_of_nonneg
    (fun y => f (y-z)) v (hR:=hv.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul,integral_sub_right_eq_self] at h
  exact h

variable {n : ℕ}
theorem stretch_pos (hn : 0 < n) : 0 < stretch n := by unfold stretch;positivity

theorem blur_near (hn : 0 < n) {p x : E d} (hp : ‖p‖ < 1) (hx : blurDensity n p x ≠ 0) :
    ‖x‖ < 1 ∧ dist x p ≤ 2/(n:ℝ) := by
  have u : 0 < (n:ℝ) := by positivity
  have v := stretch_pos hn
  have small : ‖stretch n • x - (n:ℝ)^2 • p‖ < n := by
    by_contra! bad
    exact hx (by simp [blurDensity,noiseCut,max_eq_left (sub_nonpos.mpr bad)])
  constructor
  · have b := norm_sub_norm_le (stretch n • x) ((n:ℝ)^2 • p)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg v.le,Real.norm_of_nonneg (sq_nonneg _)] at b
    apply lt_of_mul_lt_mul_left _ v.le
    have q := b.trans_lt small
    unfold stretch at *
    nlinarith [mul_lt_mul_of_pos_left hp (sq_pos_of_pos u)]
  · have e : stretch n • (x-p) = (stretch n • x - (n:ℝ)^2 • p) - (n:ℝ) • p := by
      rw [smul_sub,show stretch n • p = (n:ℝ)^2 • p + (n:ℝ) • p from add_smul _ _ _]
      abel
    have g := norm_sub_le (stretch n • x - (n:ℝ)^2 • p) ((n:ℝ) • p)
    rw [← e,norm_smul,norm_smul,Real.norm_of_nonneg v.le,Real.norm_of_nonneg u.le] at g
    rw [dist_eq_norm,le_div_iff₀ u]
    apply le_of_mul_le_mul_right _ u
    unfold stretch at g small
    nlinarith [mul_lt_mul_of_pos_left hp u, mul_nonneg u.le (norm_nonneg (x-p))]

theorem blur_unit (hn : 0 < n) (hm : 0 < noiseMass d n) {p : E d} (hp : ‖p‖ < 1) :
    (∫ x, blurDensity n p x ∂freqVol d) = 1 := by
  have e : (∫ x, blurDensity n p x) = ∫ x, blurDensity n p x ∂freqVol d := by
    apply Eq.symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x h
    by_contra hx
    exact h (by simpa [freqBall] using (blur_near hn hp hx).1)
  rw [← e]
  unfold blurDensity
  rw [integral_const_mul,scale_shift _ (stretch_pos hn)]
  change _ * (_ * noiseMass d n) = _
  have a := stretch_pos hn
  field_simp

theorem blur_range (hn : 0 < n) (hm : 0 < noiseMass d n) (p x : E d) :
    0 ≤ blurDensity n p x ∧ blurDensity n p x ≤ stretch n^d / noiseMass d n := by
  have a := stretch_pos hn
  exact ⟨mul_nonneg (by positivity) (noiseCut_range n _).1,
    mul_le_of_le_one_right (by positivity) ((noiseCut_range n _).2.1.trans (noiseCut_range n _).2.2)⟩

theorem blur_cont (d n : ℕ) : Continuous (fun z : EP d => blurDensity n z.1 z.2) := by
  unfold blurDensity noiseCut damp
  fun_prop

end PlaneWave
