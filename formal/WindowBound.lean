import ShiftWindow
import WeightedAverage
import ClipSeparation

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

theorem separated_cost {k : EP d → ℝ} (hk : SeparatedK k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ μ : Measure (E d), IsProbabilityMeasure σ →
      IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) → ∀ a,
        shiftCost σ μ k a ≤ C * boxEnergy σ μ := by
  induction hk with
  | pair hf hg => exact tensor_cost hf hg
  | add hk hl a b =>
    obtain ⟨A,ha,i⟩ := a
    obtain ⟨B,hb,j⟩ := b
    refine ⟨A+B,add_nonneg ha hb,?_⟩
    intro σ μ hs hm supp x
    rw [add_mul]
    exact (add_cost σ (pair_integrable supp hk.cont) (pair_integrable supp hl.cont) x).trans
      (add_le_add (i σ μ hs hm supp x) (j σ μ hs hm supp x))

theorem separated_window {k : EP d → ℝ} (hk : SeparatedK k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ μ : Measure (E d), IsProbabilityMeasure σ →
      IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) → ∀ R : ℝ,
      (∀ᵐ v ∂σ.prod σ, ‖v.1-v.2‖ ≤ R) →
      (∫ x in Metric.ball 0 R, |signal μ k x|) ≤
        volume.real (Metric.ball (0:E d) (2*R)) * (C * boxEnergy σ μ) := by
  obtain ⟨C,hc,h⟩ := separated_cost hk
  refine ⟨C,hc,?_⟩
  intro σ μ hs hm supp R span
  have i := pair_integrable supp hk.cont
  exact window_average σ span (signal_cont i).abs (fun _ => abs_nonneg _)
    (fun x => by simpa [Real.norm_eq_abs] using signal_bound i x) (h σ μ hs hm supp)

theorem unit_window (σ μ : Measure (E d)) [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) {R : ℝ} (span : ∀ᵐ v ∂σ.prod σ, ‖v.1-v.2‖ ≤ R)
    {f : E d → ℝ} (hf : Continuous f) {C : ℝ} (b : ∀ p : E d, ‖p‖ < 1 → ‖f p‖ ≤ C) :
    (∫ x in Metric.ball 0 R, signal μ (tensorK f f) x) ≤
      volume.real (Metric.ball (0:E d) (2*R)) * (C^2 * boxEnergy σ μ) := by
  have i := unit_integrable supp hf
  have j : Integrable (tensorK f f) (μ.prod μ) := i.mul_prod i
  apply window_average (M:=∫ z, ‖tensorK f f z‖ ∂μ.prod μ) σ span (signal_cont j) _ _ (diagonal_bound σ supp hf b)
  · intro x
    rw [tensor_signal i i]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · exact fun x => (le_abs_self _).trans (signal_bound j x)
end PlaneWave
