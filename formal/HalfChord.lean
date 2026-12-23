import WeakCut
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory Set Real Filter
open scoped ContDiff
set_option maxHeartbeats 1800000
variable {d : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- A weighted second moment controls the square of the mean. -/
theorem moment {f : X → ℂ} {w : X → ℝ} (hw : Integrable w μ)
    (n : ∀ x, 0 ≤ w x) (m : ∫ x, w x ∂μ ≤ 1)
    (i : Integrable (fun x => w x • f x) μ)
    (j : Integrable (fun x => w x * ‖f x‖^2) μ) :
    ‖∫ x, w x • f x ∂μ‖^2 ≤ ∫ x, w x * ‖f x‖^2 ∂μ := by
  let N := ‖∫ x, w x • f x ∂μ‖
  have a : 0 ≤ N := norm_nonneg _
  have h : 2*N * (∫ x, ‖w x • f x‖ ∂μ) ≤
      (∫ x, w x * ‖f x‖^2 ∂μ) + N^2 * ∫ x, w x ∂μ := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add j (hw.const_mul _)]
    refine integral_mono (i.norm.const_mul _) (j.add (hw.const_mul _)) ?_
    intro x
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (n x)]
    nlinarith only [mul_nonneg (n x) (sq_nonneg (N-‖f x‖))]
  have b : N ≤ ∫ x, ‖w x • f x‖ ∂μ := norm_integral_le_integral_norm _
  change N^2 ≤ _
  nlinarith only [h,mul_le_mul_of_nonneg_left b a,mul_le_mul_of_nonneg_left m (sq_nonneg N)]

def step (x y : E d) := (2:ℝ)⁻¹ • (y-x)
def path (x y : E d) (t : ℝ) := x + t • step x y
def cost (G : E d → ℝ) (x y : E d) := ∫ t in Icc (0:ℝ) 1, G (path x y t)

theorem path_eq (x y : E d) (t : ℝ) :
    path x y t = (1-t/2) • x + (t/2) • y := by
  simp only [path,step,smul_smul,div_eq_mul_inv,smul_sub,sub_smul,one_smul]
  abel

theorem path_end (x y : E d) : path x y 1 = path y x 1 := by
  rw [path_eq,path_eq,show (1:ℝ)-1/2=1/2 by norm_num,add_comm]

theorem step_norm (x y : E d) : ‖step x y‖ ≤ ‖x-y‖ := by
  rw [step,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem half_estimate {x y : E d} {F : E d → ℂ} {G : E d → ℝ}
    {δ : ℝ} (cg : Continuous G) (cd : ContDiff ℝ 1 F)
    (b : ∀ t ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ F (path x y t) (step x y)‖^2 ≤ δ^2 * G (path x y t)) :
    ‖F (path x y 1) - F x‖^2 ≤ δ^2 * cost G x y := by
  let f (t : ℝ) := fderiv ℝ F (path x y t) (step x y)
  have p : Continuous (path x y) := by unfold path;fun_prop
  have c : Continuous f := ((cd.continuous_fderiv le_rfl).comp p).clm_apply continuous_const
  have a (t : ℝ) : HasDerivAt (F ∘ path x y) (f t) t := by
    refine ((cd.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt t ?_
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (step x y)).const_add x)
  have e : (∫ t in Icc (0:ℝ) 1, f t) = F (path x y 1) - F x := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => a t) (c.intervalIntegrable _ _)]
    simp [path]
  have i := c.continuousOn.integrableOn_compact (μ:=volume) (K:=Icc (0:ℝ) 1) isCompact_Icc
  have j := (c.norm.pow 2).continuousOn.integrableOn_compact (μ:=volume) (K:=Icc (0:ℝ) 1) isCompact_Icc
  have h := moment (μ:=volume.restrict (Icc (0:ℝ) 1)) (w:=fun _ => 1) (f:=f)
    (integrable_const _) (fun _ => zero_le_one) (by simp [Measure.real]) (by simpa using i) (by simpa using j)
  simp only [one_smul,one_mul,e] at h
  rw [cost,← integral_const_mul]
  exact h.trans (integral_mono_ae j
    (((cg.comp p).continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => b t ht))

end Rellich
