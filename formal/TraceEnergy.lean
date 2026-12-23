import TraceComparison
import Arbitrary

noncomputable section
namespace PlaneWave
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ} {Ω : Set (E d)}
set_option maxHeartbeats 1800000

def clipEnergy (Ω : Set (E d)) (μ : Measure (E d)) :=
  weyl Ω * ∫ z, clipped z.1 z.2 * power (spatial Ω) (z.1-z.2) ∂μ.prod μ

theorem high_ratio_gives_measure {C : ℝ} (hc : 0 < C) (hd : 2 ≤ d) (a : Admissible Ω)
    (large : ENNReal.ofReal C < bestRatio Ω) :
    ∃ μ : Measure (E d), IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ‖p‖ < 1) ∧
      C * clipEnergy Ω μ < 1 := by
  obtain ⟨η,hη⟩ := lt_iSup_iff.mp large
  obtain ⟨he,hr⟩ := lt_iSup_iff.mp hη
  haveI : NeZero d := ⟨by omega⟩
  haveI : IsProbabilityMeasure (spatial Ω) :=
    cond_isProbabilityMeasure_of_finite (a.1.measure_pos volume a.2.1).ne'
      a.2.2.1.measure_lt_top.ne
  haveI := he.1
  have t := trim_energy (spatial Ω) η he.2.1 he.2.2
  refine ⟨trimmed η,t.1,trim_support η,?_⟩
  have hw := weyl_pos a
  have hq : 0 < squareMass Ω η := by
    by_contra! h
    exact (sq_pos_of_pos he.2.2).not_ge
      ((full_trace a η he).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h))
  let tr := (∫ p, deficit p ∂η)^2
  have ht : 0 < tr := sq_pos_of_pos he.2.2
  change ENNReal.ofReal C < ENNReal.ofReal tr / ENNReal.ofReal (weyl Ω * squareMass Ω η) at hr
  rw [← ENNReal.ofReal_div_of_pos (mul_pos hw hq),ENNReal.ofReal_lt_ofReal_iff
    (div_pos ht (mul_pos hw hq)),lt_div_iff₀ (mul_pos hw hq)] at hr
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.2 hw.le) hc.le)
  change C * (weyl Ω * (squareMass Ω η / tr)) < 1
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ ht,one_mul]
  exact hr

theorem bad_at_every_domain {C : ℝ} (hc : 0 < C) (large : ENNReal.ofReal C < traceConstant)
    (hd : 2 ≤ d) (a : Admissible Ω) :
    ∃ μ : Measure (E d), IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, ‖p‖ < 1) ∧
      C * clipEnergy Ω μ < 1 :=
  high_ratio_gives_measure hc hd a (large.trans_le
    (iInf_le_of_le d (iInf_le_of_le hd (iInf_le_of_le Ω (iInf_le_of_le a le_rfl)))))
end PlaneWave
