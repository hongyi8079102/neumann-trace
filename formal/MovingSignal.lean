import TraceEnergy
import Regularize

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

abbrev EP (d : ℕ) := E d × E d
def signal (μ : Measure (E d)) (k : EP d → ℝ) (x : E d) :=
  ∫ z, k z * cos ⟪z.1-z.2,x⟫ ∂μ.prod μ

def boxEnergy (σ μ : Measure (E d)) :=
  ∫ z, clipped z.1 z.2 * power σ (z.1-z.2) ∂μ.prod μ

def tensorK (f g : E d → ℝ) (z : EP d) := f z.1 * g z.2

theorem prod_full {μ : Measure (E d)} [IsFiniteMeasure μ] {P : E d → Prop}
    (h : ∀ᵐ p ∂μ, P p) : ∀ᵐ z ∂μ.prod μ, P z.1 ∧ P z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

theorem unit_bound {f : E d → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : E d, ‖p‖ < 1 → ‖f p‖ ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:E d) 1).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|C|,abs_nonneg _,fun p hp => (h p (by simpa using hp.le)).trans (le_abs_self _)⟩

variable {μ : Measure (E d)} [IsProbabilityMeasure μ] {k : EP d → ℝ}

theorem pair_integrable (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) (hk : Continuous k) :
    Integrable k (μ.prod μ) := by
  have c := isCompact_closedBall (0:E d) 1
  obtain ⟨C,h⟩ := (c.prod c).exists_bound_of_continuousOn hk.continuousOn
  apply Integrable.of_bound hk.aestronglyMeasurable C
  filter_upwards [prod_full supp] with z hz
  exact h z ⟨by simpa using hz.1.le,by simpa using hz.2.le⟩

section
omit [IsProbabilityMeasure μ]
theorem signal_int (i : Integrable k (μ.prod μ)) (x : E d) :
    Integrable (fun z => k z * cos ⟪z.1-z.2,x⟫) (μ.prod μ) := by
  refine i.mono (i.1.mul (by fun_prop)) (Eventually.of_forall fun z => ?_)
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

theorem signal_cont (i : Integrable k (μ.prod μ)) : Continuous (signal μ k) := by
  refine continuous_of_dominated (F:=fun x z => k z * cos ⟪z.1-z.2,x⟫)
    (fun x => (signal_int i x).1) ?_ i.norm (Eventually.of_forall fun z => by fun_prop)
  intro x
  refine Eventually.of_forall fun z => ?_
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

theorem signal_bound (i : Integrable k (μ.prod μ)) (x : E d) :
    ‖signal μ k x‖ ≤ ∫ z, ‖k z‖ ∂μ.prod μ := by
  apply norm_integral_le_of_norm_le i.norm
  refine Eventually.of_forall fun z => ?_
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

end

theorem tensor_signal {f g : E d → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (x : E d) :
    signal μ (tensorK f g) x =
      (∫ p, f p * cos ⟪p,x⟫ ∂μ) * (∫ p, g p * cos ⟪p,x⟫ ∂μ) +
      (∫ p, f p * sin ⟪p,x⟫ ∂μ) * (∫ p, g p * sin ⟪p,x⟫ ∂μ) := by
  have b {a : E d → ℝ} (ha : Integrable a μ) {r : ℝ → ℝ} (hr : Continuous r)
      (h : ∀ t, |r t| ≤ 1) : Integrable (fun p => a p * r ⟪p,x⟫) μ := by
    refine ha.mono (ha.1.mul (by fun_prop)) (Eventually.of_forall fun p => ?_)
    rw [norm_mul,Real.norm_eq_abs (r _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (h _)
  have c := (b hf continuous_cos abs_cos_le_one).mul_prod (b hg continuous_cos abs_cos_le_one)
  have s := (b hf continuous_sin abs_sin_le_one).mul_prod (b hg continuous_sin abs_sin_le_one)
  rw [← integral_prod_mul,← integral_prod_mul,← integral_add c s]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [tensorK,inner_sub_left,cos_sub]
  ring
end PlaneWave
