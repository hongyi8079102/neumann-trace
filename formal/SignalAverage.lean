import MovingSignal

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

theorem clipped_cont : Continuous (fun z : EP d => clipped z.1 z.2) := by
  have m (x : ℝ) : 0 < max (3/20) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold clipped Upper.K side sep deficit
  fun_prop (disch := intros; exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (m _)) (m _)).ne')

theorem clipped_one (z : EP d) : 1 ≤ clipped z.1 z.2 := by
  have m (x : ℝ) : 0 < max (3/20) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact Upper.atleast (m _) (m _) (by unfold sep; positivity)

variable {μ : Measure (E d)} [IsProbabilityMeasure μ]

theorem box_int (σ : Measure (E d)) [IsProbabilityMeasure σ] (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) :
    Integrable (fun z => clipped z.1 z.2 * power σ (z.1-z.2)) (μ.prod μ) := by
  have i := pair_integrable supp clipped_cont
  refine i.mono (i.1.mul ((power_measurable σ).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have a := power_cos σ (z.1-z.2) 0
  rw [inner_zero_right,cos_zero,mul_one] at a
  rw [a]
  simpa using norm_integral_le_of_norm_le_const (μ:=σ.prod σ)
    (f:=fun v => cos ⟪z.1-z.2,(0:E d)+v.1-v.2⟫)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem box_nonneg (σ μ : Measure (E d)) : 0 ≤ boxEnergy σ μ :=
  integral_nonneg fun z => mul_nonneg (zero_le_one.trans (clipped_one z)) (Complex.normSq_nonneg _)

theorem signal_translate (σ : Measure (E d)) [IsProbabilityMeasure σ]
    {k : EP d → ℝ} (hk : Continuous k) (i : Integrable k (μ.prod μ)) (a : E d) :
    (∫ v, signal μ k (a+v.1-v.2) ∂σ.prod σ) =
    ∫ z, k z * (power σ (z.1-z.2) * cos ⟪z.1-z.2,a⟫) ∂μ.prod μ := by
  let F := fun (v z : EP d) => k z * cos ⟪z.1-z.2,a+v.1-v.2⟫
  have j : Integrable (Function.uncurry F) ((σ.prod σ).prod (μ.prod μ)) := by
    refine ((integrable_const (1:ℝ)).mul_prod i).mono (by unfold Function.uncurry F; fun_prop)
      (Eventually.of_forall fun v => ?_)
    simp only [Function.uncurry,F,norm_mul,one_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  unfold signal
  rw [integral_integral_swap j]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [F,integral_const_mul,power_cos]

theorem diagonal_bound (σ : Measure (E d)) [IsProbabilityMeasure σ]
    (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) {f : E d → ℝ} (hf : Continuous f)
    {C : ℝ} (b : ∀ p : E d, ‖p‖ < 1 → ‖f p‖ ≤ C) (a : E d) :
    (∫ v, signal μ (tensorK f f) (a+v.1-v.2) ∂σ.prod σ) ≤ C^2 * boxEnergy σ μ := by
  have hc : Continuous (tensorK f f) := by unfold tensorK; fun_prop
  have i := pair_integrable supp hc
  rw [signal_translate σ hc i,boxEnergy,← integral_const_mul]
  have j := (box_int σ supp).const_mul (C^2)
  have p : ∀ᵐ z ∂μ.prod μ,
      ‖tensorK f f z * (power σ (z.1-z.2) * cos ⟪z.1-z.2,a⟫)‖ ≤
        C^2 * (clipped z.1 z.2 * power σ (z.1-z.2)) := by
    filter_upwards [prod_full supp] with z hz
    have hn : 0 ≤ power σ (z.1-z.2) := Complex.normSq_nonneg _
    have r := mul_le_mul (b _ hz.1) (b _ hz.2) (norm_nonneg _) ((norm_nonneg _).trans (b _ hz.1))
    rw [tensorK,norm_mul,norm_mul,norm_mul,Real.norm_eq_abs (cos _),Real.norm_eq_abs (power _ _),
      abs_of_nonneg hn,sq]
    exact mul_le_mul r ((mul_le_of_le_one_right hn (abs_cos_le_one _)).trans
      (le_mul_of_one_le_left hn (clipped_one z))) (by positivity) (by exact mul_self_nonneg C)
  have m : Measurable (fun z : EP d => power σ (z.1-z.2)) :=
    (power_measurable σ).comp (measurable_fst.sub measurable_snd)
  exact integral_mono_ae (j.mono' (hc.measurable.mul (m.mul (by fun_prop))).aestronglyMeasurable p) j (p.mono fun _ h => (le_abs_self _).trans h)
end PlaneWave
