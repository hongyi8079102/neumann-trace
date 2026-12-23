import SphereRows
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem compact_int {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (c : Continuous f) : Integrable f ν :=
  compact_average isCompact_univ (Eventually.of_forall fun _ => trivial) c

theorem compact_cs {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {f g : X → ℝ} (a : Continuous f) (b : Continuous g) :
    |∫ x, f x * g x ∂ν| ≤ √(∫ x, (f x)^2 ∂ν) * √(∫ x, (g x)^2 ∂ν) := by
  have p : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have m {w : X → ℝ} (h : Continuous w) : MemLp w (ENNReal.ofReal 2) ν := by
    simpa using (memLp_two_iff_integrable_sq (μ:=ν) h.aestronglyMeasurable).mpr
      (compact_int (h.pow 2))
  have l := integral_mul_norm_le_Lp_mul_Lq p (m a) (m b)
  simp only [rpow_two,Real.norm_eq_abs,sq_abs,← sqrt_eq_rpow] at l
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  simpa only [Real.norm_eq_abs,abs_mul] using l

variable {d : ℕ} {F : ℝ → ℝ}

theorem shell_swap (F : ℝ → ℝ) (r t : ℝ) (p q : Dir d) :
    shellPair r t F (p,q) = shellPair r t F (q,p) := by
  unfold shellPair
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real,norm_smul,mem_sphere_zero_iff_norm.mp p.property,
    mem_sphere_zero_iff_norm.mp q.property,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (p:E d) (q:E d)]

theorem shell_marginal (c : Continuous F) (r t : ℝ) (p : Dir d)
    {f : Dir d → ℝ} (a : Continuous f) :
    (∫ z, shellPair r t F z * f z.1 ∂(surface d).prod (surface d)) =
    (∫ v, shellPair r t F (p,v) ∂surface d) * ∫ u, f u ∂surface d := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rw [integral_prod (μ:=surface d) (ν:=surface d) (fun z => shellPair r t F z * f z.1) (compact_int ((shell_cont c r t).mul (a.comp continuous_fst))),
    ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by dsimp only; rw [integral_mul_const,shell_rows c r t u p]

/-- The surface need not have mass one. Both sides scale quadratically. -/
theorem shell_schur (c : Continuous F) (h : ∀ x, 0 ≤ F x) (r t : ℝ) (p : Dir d)
    {f g : Dir d → ℝ} (a : Continuous f) (b : Continuous g) :
    |∫ z, shellPair r t F z * (f z.1 * g z.2) ∂(surface d).prod (surface d)| ≤
      (∫ v, shellPair r t F (p,v) ∂surface d) *
        (√(∫ u, (f u)^2 ∂surface d) * √(∫ v, (g v)^2 ∂surface d)) := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let k := shellPair (d:=d) r t F
  let m := ∫ v, shellPair r t F (p,v) ∂surface d
  have n (z) : 0 ≤ k z := h _
  have hm : 0 ≤ m := integral_nonneg fun v => h _
  have e : (∫ z, k z * (g z.2)^2 ∂(surface d).prod (surface d)) =
      m * ∫ v, (g v)^2 ∂surface d := by
    rw [← integral_prod_swap]
    simpa only [k,Prod.swap, shell_swap F r t _ _] using shell_marginal c r t p (b.pow 2)
  have ck : Continuous k := shell_cont c r t
  have l := compact_cs ((surface d).prod (surface d))
    (ck.sqrt.mul (a.comp continuous_fst)) (ck.sqrt.mul (b.comp continuous_snd))
  simp only [Function.comp_apply,mul_pow,sq_sqrt (n _),mul_mul_mul_comm (√(k _)) _ (√(k _)),
    Real.mul_self_sqrt (n _)] at l
  rw [e,shell_marginal c r t p (a.pow 2),sqrt_mul hm,sqrt_mul hm,
    mul_mul_mul_comm,mul_self_sqrt hm] at l
  exact l

end PlaneWave
