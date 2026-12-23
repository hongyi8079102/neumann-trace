import TraceEnergy
import DualWitness
import ScalarBands

noncomputable section
namespace PlaneWave
open MeasureTheory Upper
open scoped ENNReal
set_option maxHeartbeats 1800000

/-- Geometric input from Sections 5 and 6. The domain must work simultaneously
for every probability of bounded clipped energy, including atomic measures. -/
def radialTransfer : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (_ : 2 ≤ d) (Ω : Set (E d)), Admissible Ω ∧
      ∀ μ : Measure (E d), IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) →
        clipEnergy Ω μ ≤ 2 → ∃ f : ℝ → ℝ, MemLp f 2 halfLine ∧
          (∀ᵐ s ∂halfLine, 0 ≤ f s) ∧ 1-ε ≤ totalMass f ∧
          totalEnergy f ≤ clipEnergy Ω μ + ε

theorem ceiling_of_transfer (geo : radialTransfer) (num : witnessBound) :
    traceConstant < 3663/5000 := by
  have h : ENNReal.ofReal (73258/100000) < (3663/5000:ℝ≥0∞) := by
    have e : ENNReal.ofReal (3663/5000) = 3663/5000 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [← e,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  by_contra! bad
  obtain ⟨d,hd,Ω,a,next⟩ := geo (1/1000000) (by norm_num)
  obtain ⟨μ,hμ,supp,lo⟩ := bad_at_every_domain (by norm_num) (h.trans_le bad) hd a
  obtain ⟨f,hf,pos,mass,bound⟩ := next μ hμ supp (by linarith only [lo])
  have cert := scaled_dual (by norm_num : (0:ℝ)<3/10) (by norm_num) hf
    witness_mem pos (by norm_num : (0:ℝ) ≤ 73258/100000)
  unfold witnessBound at num
  linarith only [cert,num,lo,mass,bound]

theorem both_of_inputs
    (finite : ∀ d : ℕ, 3 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d)
    (bands : scalarBands) (geo : radialTransfer) (num : witnessBound) :
    CountingClaim ∧ TraceClaim := by
  obtain ⟨count,lower⟩ := lower_bounds_of_scalar_bands finite bands
  exact ⟨count,lower,ceiling_of_transfer geo num⟩
end PlaneWave
