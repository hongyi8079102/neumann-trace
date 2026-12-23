import SignalAverage

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

variable {μ : Measure (E d)} [IsProbabilityMeasure μ]

theorem unit_integrable (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) {f : E d → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C,_,h⟩ := unit_bound hf
  exact Integrable.of_bound hf.aestronglyMeasurable C (supp.mono h)

theorem tensor_abs {f g : E d → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (x : E d) :
    |signal μ (tensorK f g) x| ≤
      signal μ (tensorK f f) x + signal μ (tensorK g g) x := by
  rw [tensor_signal hf hg,tensor_signal hf hf,tensor_signal hg hg]
  generalize (∫ p, f p * cos ⟪p,x⟫ ∂μ) = a
  generalize (∫ p, f p * sin ⟪p,x⟫ ∂μ) = b
  generalize (∫ p, g p * cos ⟪p,x⟫ ∂μ) = c
  generalize (∫ p, g p * sin ⟪p,x⟫ ∂μ) = e
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a+c),sq_nonneg (b+e),sq_nonneg (a-c),sq_nonneg (b-e)]

omit [IsProbabilityMeasure μ] in
theorem shift_integrable (σ : Measure (E d)) [IsProbabilityMeasure σ]
    {k : EP d → ℝ} (i : Integrable k (μ.prod μ)) (a : E d) :
    Integrable (fun v => signal μ k (a+v.1-v.2)) (σ.prod σ) := by
  have c := signal_cont i
  exact Integrable.of_bound (by fun_prop) _ (Eventually.of_forall fun _ => signal_bound i _)

def shiftCost (σ μ : Measure (E d)) (k : EP d → ℝ) (a : E d) :=
  ∫ v, |signal μ k (a+v.1-v.2)| ∂σ.prod σ

theorem tensor_cost {f g : E d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ μ : Measure (E d), IsProbabilityMeasure σ →
      IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) → ∀ a,
        shiftCost σ μ (tensorK f g) a ≤ C * boxEnergy σ μ := by
  obtain ⟨A,_,u⟩ := unit_bound hf
  obtain ⟨B,_,v⟩ := unit_bound hg
  refine ⟨A^2+B^2,by positivity,?_⟩
  intro σ ν hσ hν supp a
  have i := unit_integrable supp hf
  have j := unit_integrable supp hg
  have t {l r : E d → ℝ} (p : Integrable l ν) (q : Integrable r ν) :=
    shift_integrable σ (k:=tensorK l r) (p.mul_prod q) a
  rw [add_mul]
  refine le_trans ?_ (add_le_add (diagonal_bound σ supp hf u a) (diagonal_bound σ supp hg v a))
  rw [← integral_add (t i i) (t j j)]
  exact integral_mono (t i j).abs ((t i i).add (t j j)) fun _ => tensor_abs i j _

omit [IsProbabilityMeasure μ] in
theorem add_cost (σ : Measure (E d)) [IsProbabilityMeasure σ] {k l : EP d → ℝ}
    (i : Integrable k (μ.prod μ)) (j : Integrable l (μ.prod μ)) (a : E d) :
    shiftCost σ μ (k+l) a ≤ shiftCost σ μ k a + shiftCost σ μ l a := by
  have e (x : E d) : signal μ (k+l) x = signal μ k x + signal μ l x := by
    simp only [signal,Pi.add_apply,add_mul]
    exact integral_add (signal_int i x) (signal_int j x)
  have p := (shift_integrable σ i a).abs
  have q := (shift_integrable σ j a).abs
  unfold shiftCost
  rw [← integral_add p q]
  apply integral_mono (shift_integrable σ (i.add j) a).abs (p.add q)
  intro v
  simp only [Pi.add_apply,e]
  exact abs_add_le _ _
end PlaneWave
