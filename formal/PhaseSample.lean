import FiniteBits
import StripeSlope
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

def lit (U : Set (ℝ × Ω)) (t : ℝ) (θ : Ω) :=
  U.indicator (1 : ℝ × Ω → ℝ) (t,θ)

/-- Use the same slope and phase for every site in a finite list. -/
theorem sample_field (d : ℕ) {U : Set (ℝ × Ω)} (m : MeasurableSet U)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ∀ t, (∫ θ, lit U t θ ∂μ) = fill)
    (b : ∀ r s, HasSum (fun j => mode j (s-r))
      ((∫ θ, lit U r θ * lit U s θ ∂μ) - fill^2)) :
    BinaryField d := by
  intro I inst p
  let ν := (slope d).prod μ
  let S (i : I) : Set (E d × Ω) := (fun z => (angle (p i) z.1,z.2)) ⁻¹' U
  have ms (i : I) : MeasurableSet (S i) :=
    m.preimage (by unfold angle;fun_prop)
  obtain ⟨w,h,u,v⟩ := binary_push ms ν
  let F (i : I) := (S i).indicator (1 : E d × Ω → ℝ)
  have iF (i : I) : Integrable (F i) ν := (integrable_const (1:ℝ)).indicator (ms i)
  have e (i : I) (h : E d) (θ : Ω) : F i (h,θ) = lit U (angle (p i) h) θ := by
    simp [F,S,lit,indicator]
  refine ⟨I → Bool,inferInstance,w,fun a i => a i = true,h,fun i => ?_,fun i j => ?_⟩
  · refine Eq.trans ?_ ((u i).trans ((integral_prod _ (iF i)).trans ?_))
    · apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x i = true <;> simp [hx]
    change (∫ h, ∫ θ, F i (h,θ) ∂μ ∂slope d) = fill
    simp_rw [e,a]
    simp
  · have t : Integrable (fun z => F i z * F j z) ν := by
      have q : (fun z => F i z * F j z) = (S j).indicator (F i) := by
        funext z
        by_cases k : z ∈ S j <;> simp [F,k]
      rw [q]
      exact (iF i).indicator (ms j)
    refine Eq.trans ?_ ((v i j).trans ((integral_prod _ t).trans ?_))
    · apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x i = true <;> by_cases hy : x j = true <;> simp [hx,hy]
    apply mode_integral (p j-p i) t.integral_prod_left
    intro z
    simp_rw [e]
    rw [show angle (p j-p i) z = angle (p j) z - angle (p i) z by
      simp [angle,inner_sub_left]]
    exact b _ _

end Mosaic
