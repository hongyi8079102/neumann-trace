import GaussMoments

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000

def tailTerm (k : ℕ) (x v : ℝ) := v^k * exp (-v^2/2-x*v)
def tailMoment (k : ℕ) (x : ℝ) := ∫ v in Ioi (0:ℝ), tailTerm k x v
def complementaryError (x : ℝ) := 2 / √π * ∫ r in Ioi x, exp (-r^2)

theorem tail_integrable (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (tailTerm k x) (Ioi 0) := by
  have i := integrableOn_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=(k:ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  apply Integrable.mono' i (by unfold tailTerm; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have a := mem_Ioi.mp hv
  rw [tailTerm,Real.norm_eq_abs,abs_of_pos (by positivity),rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith [mul_nonneg hx a.le]

theorem tail_decreasing (k : ℕ) : AntitoneOn (tailMoment k) (Ici (0:ℝ)) := by
  intro x hx y hy h
  apply integral_mono_ae (tail_integrable k hy) (tail_integrable k hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have a := mem_Ioi.mp hv
  unfold tailTerm
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h a.le) _)) (by positivity)

theorem tail_zero (x : ℝ) :
    tailMoment 0 x = √(π/2)*exp (x^2/2)*complementaryError (x/√2) := by
  let f := fun v : ℝ => (x+v)/√2
  have a : 0 < √(2:ℝ) := by positivity
  have der (v : ℝ) : HasDerivAt f (1/√2) v :=
    ((hasDerivAt_id' v).const_add x).div_const _
  have j : InjOn f (Ioi 0) := by
    intro v _ w _ h
    exact add_left_cancel ((div_left_inj' a.ne').mp h)
  have i : f '' Ioi 0 = Ioi (x/√2) := by
    ext t
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (div_lt_div_iff_of_pos_right a).mpr (lt_add_of_pos_right _ (mem_Ioi.mp hv))
    · intro ht
      exact ⟨t*√2-x,sub_pos.mpr ((div_lt_iff₀ a).mp ht),
        by unfold f; rw [add_sub_cancel, mul_div_cancel_right₀ _ a.ne']⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ => (der v).hasDerivWithinAt) j (fun r => exp (-r^2))
  rw [i] at h
  unfold tailMoment complementaryError
  rw [h,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  dsimp only
  rw [tailTerm,pow_zero,one_mul,smul_eq_mul,abs_of_pos (by positivity),sqrt_div pi_pos.le]
  have k : -v^2/2-x*v = x^2/2 + -(f v)^2 := by
    unfold f
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [k,exp_add]
  have p := pi_pos
  field_simp
  linear_combination exp (x^2/2) * exp (-f v ^ 2) * √π * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem tail_recurrence (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    tailMoment (k+1) x = (0:ℝ)^k + k*tailMoment (k-1) x - x*tailMoment k x := by
  have der (v : ℝ) : HasDerivAt (tailTerm k x)
      (k*tailTerm (k-1) x v - x*tailTerm k x v - tailTerm (k+1) x v) v := by
    have h := hasDerivAt_id' v
    convert (h.fun_pow k).fun_mul ((((h.fun_pow 2).neg.div_const 2).sub (h.const_mul x)).exp) using 1
    unfold tailTerm
    rw [pow_succ]
    norm_num
    ring
  have t : Tendsto (tailTerm k x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero k) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
      unfold tailTerm
      positivity
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with v hv
      have p : 0 ≤ v := by linarith
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg p k)
      rw [exp_le_exp]
      nlinarith [mul_nonneg hx p]
  have i (m : ℕ) := tail_integrable m hx
  have a := (i (k-1)).const_mul (k:ℝ)
  have b := (i k).const_mul x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => der v) ((a.sub b).sub (i (k+1))) t
  rw [integral_sub (f:=fun v => (k:ℝ)*tailTerm (k-1) x v-x*tailTerm k x v) (a.sub b) (i (k+1)),integral_sub a b,integral_const_mul,integral_const_mul,
    show tailTerm k x 0 = 0^k by simp [tailTerm]] at h
  unfold tailMoment
  linarith only [h]
end PlaneWave
