import MovingSignal

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

theorem translated_window {R : ℝ} {v : E d} (hv : ‖v‖ ≤ R) {F : E d → ℝ}
    (c : Continuous F) (nn : ∀ x, 0 ≤ F x) :
    (∫ x in Metric.ball 0 R, F x) ≤
      ∫ x in Metric.ball 0 (2*R), F (x+v) := by
  let B := Metric.ball (0:E d) R
  let D := Metric.ball (0:E d) (2*R)
  let T := fun x => x+v
  have sub : T ⁻¹' B ⊆ D := by
    intro x hx
    have l : ‖x+v‖ < R := by rw [← dist_zero_right]; exact hx
    have t := norm_sub_le (x+v) v
    rw [add_sub_cancel_right] at t
    change dist x 0 < 2*R; rw [dist_zero_right]; linarith
  have m : MeasurableSet (T ⁻¹' B) := measurableSet_ball.preimage (by unfold T; fun_prop)
  have h : IntegrableOn (fun x => F (x+v)) D := by
    have a : Continuous (fun x => F (x+v)) := by fun_prop
    exact (a.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  rw [← integral_indicator (s:=B) measurableSet_ball,← integral_add_right_eq_self _ v]
  have e : (fun x => B.indicator F (x+v)) = (T ⁻¹' B).indicator (fun x => F (x+v)) := by
    funext x
    by_cases h : x+v ∈ B <;> simp [T,h]
  rw [e,integral_indicator m]
  exact setIntegral_mono_set h (Eventually.of_forall fun x => nn _) (Eventually.of_forall sub)

theorem window_average (σ : Measure (E d)) [IsProbabilityMeasure σ]
    {R : ℝ} (span : ∀ᵐ v ∂σ.prod σ, ‖v.1-v.2‖ ≤ R)
    {F : E d → ℝ} (c : Continuous F) (nn : ∀ x, 0 ≤ F x) {M : ℝ} (b : ∀ x, F x ≤ M)
    {P : ℝ} (p : ∀ a, (∫ v, F (a+v.1-v.2) ∂σ.prod σ) ≤ P) :
    (∫ x in Metric.ball 0 R, F x) ≤ volume.real (Metric.ball (0:E d) (2*R)) * P := by
  let D := Metric.ball (0:E d) (2*R)
  letI : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let G := fun (x : E d) (v : EP d) => F (x+v.1-v.2)
  have i : Integrable (Function.uncurry G) ((volume.restrict D).prod (σ.prod σ)) := by
    apply Integrable.of_bound (by unfold Function.uncurry G; fun_prop) M
    exact Eventually.of_forall fun z => by
      simp only [Function.uncurry,G,Real.norm_eq_abs,abs_of_nonneg (nn _)]
      exact b _
  have h : (∫ x in D, ∫ v, G x v ∂σ.prod σ) ≤ ∫ _x in D, P :=
    integral_mono i.integral_prod_left (integrable_const _) p
  rw [integral_integral_swap i,setIntegral_const,smul_eq_mul] at h
  refine le_trans ?_ h
  have l : (∫ x in Metric.ball 0 R, F x) =
      ∫ _v, (∫ x in Metric.ball 0 R, F x) ∂σ.prod σ := by simp
  rw [l]
  apply integral_mono_ae (integrable_const _) i.integral_prod_right
  filter_upwards [span] with v hv
  simpa only [G,D,← add_sub_assoc] using translated_window hv c nn
end PlaneWave
