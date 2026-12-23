import UniformModel
import TraceCeiling

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000


open Upper

/-- Remaining analytic input. It involves only four Gaussian pair integrals. -/
def SoftRadial : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (_ : 2 ≤ d) (a : ℝ), 0 < a ∧
      ∀ μ : Measure (E d), IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) →
        softEnergy μ a ≤ 3 → ∃ f : ℝ → ℝ, MemLp f 2 halfLine ∧
          (∀ᵐ s ∂halfLine, 0 ≤ f s) ∧ 1-ε ≤ totalMass f ∧
          totalEnergy f ≤ softEnergy μ a + ε

theorem transfer_of_models (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (rad : SoftRadial) : radialTransfer := by
  intro ε h
  let η := min (ε/2) 1
  have hη : 0 < η := by unfold η; positivity
  have lo : η ≤ ε/2 := min_le_left _ _
  have hi : η ≤ 1 := min_le_right _ _
  obtain ⟨d,hd,a,ha,g⟩ := rad η hη
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨w⟩ := geo d hd
  obtain ⟨Ω,ok,b⟩ := uniform_model w ha hη
  refine ⟨d,hd,Ω,ok,?_⟩
  intro μ hm supp bound
  have t := b μ hm supp bound
  obtain ⟨f,i,p,m,e⟩ := g μ hm supp (by linarith only [hi,t,bound])
  exact ⟨f,i,p,by linarith only [m,lo,h],by linarith only [e,t,lo]⟩

theorem both_of_models
    (finite : ∀ d : ℕ, 3 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d)
    (bands : scalarBands) (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (rad : SoftRadial) (num : witnessBound) : CountingClaim ∧ TraceClaim :=
  both_of_inputs finite bands (transfer_of_models geo rad) num

end PlaneWave
