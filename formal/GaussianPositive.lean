import AngularRow

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
    {P : X → E d} {f : X → ℝ}

theorem cosine_square (c : Continuous P) (hf : Integrable f ν) (ξ : E d) :
    0 ≤ ∫ z, f z.1 * f z.2 * cos ⟪P z.1-P z.2,ξ⟫ ∂ν.prod ν := by
  have b {r : ℝ → ℝ} (hr : Continuous r) (h : ∀ t, |r t| ≤ 1) :
      Integrable (fun x => f x * r ⟪P x,ξ⟫) ν := by
    refine hf.mono (hf.1.mul (by fun_prop)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs (r _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (h _)
  have i := b continuous_cos abs_cos_le_one
  have j := b continuous_sin abs_sin_le_one
  refine le_trans (add_nonneg (mul_self_nonneg (∫ x, f x * cos ⟪P x,ξ⟫ ∂ν))
    (mul_self_nonneg (∫ x, f x * sin ⟪P x,ξ⟫ ∂ν))) (le_of_eq ?_)
  rw [← integral_prod_mul,← integral_prod_mul,← integral_add (i.mul_prod i) (j.mul_prod j)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [inner_sub_left,cos_sub]
  ring

theorem gaussian_positive (c : Continuous P) (cf : Continuous f) (hf : Integrable f ν)
    {b : ℝ} (hb : 0 < b) :
    0 ≤ ∫ z, f z.1 * f z.2 * gaussianDistance b ‖P z.1-P z.2‖ ∂ν.prod ν := by
  let a := 1/(4*b)
  have ha : 0 < a := by unfold a;positivity
  let F := fun (ξ : E d) (z : X × X) => damp a ξ *
    (f z.1*f z.2*cos ⟪P z.1-P z.2,ξ⟫)
  have j : Integrable (Function.uncurry F) (volume.prod (ν.prod ν)) := by
    refine ((damp_int ha).mul_prod (hf.mul_prod hf)).mono (by unfold Function.uncurry F damp;fun_prop)
      (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry,F,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
      (abs_nonneg _)
  have w : 0 ≤ ∫ ξ, ∫ z, F ξ z ∂ν.prod ν := by
    apply integral_nonneg
    intro ξ
    unfold F
    dsimp only [Pi.zero_apply]
    rw [integral_const_mul]
    exact mul_nonneg (exp_pos _).le (cosine_square c hf ξ)
  rw [integral_integral_swap j] at w
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (π/a)^((d:ℝ)/2))
  rw [← integral_const_mul]
  refine w.trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
  have e : -‖P z.1-P z.2‖^2/(4*a) = -(b*‖P z.1-P z.2‖^2) := by
    unfold a
    field_simp
    ring
  simp only [F,mul_left_comm (damp a _) (f _*f _),integral_const_mul,gaussianDistance]
  rw [← e,mul_left_comm ((π/a)^((d:ℝ)/2)),← damp_cos ha]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only;rw [real_inner_comm])

end PlaneWave
