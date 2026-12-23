import ProjectiveSound
import Dim02

namespace PlaneWave
open MeasureTheory

theorem planar_lens : LensEstimate 2 :=
  lens_middle le_rfl (by decide) (Projective.sound le_rfl (by decide) Projective.pass02)

theorem planar_count (Ω : Set (E 2)) (a : Admissible Ω) (R : ℝ) (hr : 0 < R) :
    3617/5000 * (weyl Ω * R^2) < (neumannCount Ω R : ℝ) :=
  count_of_lens le_rfl a hr planar_lens

theorem pointwise_trace {d : ℕ} (hd : 2 ≤ d) (inside : LensEstimate d)
    {Ω : Set (E d)} (a : Admissible Ω) : 3617/5000 < bestRatio Ω := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : IsProbabilityMeasure (spatial Ω) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (a.1.measure_pos volume a.2.1).ne' a.2.2.1.measure_lt_top.ne
  exact best_of_average Ω weight (weight_measurable d)
    (fun p hp => (weight_support p hp).trans_le (radius_range d).2)
    (open_average hd Ω a.1 a.2.1 a.2.2.1.measure_lt_top.ne
      (heat_estimate hd a.1 a.2.1 a.2.2.1) inside)

theorem planar_trace (Ω : Set (E 2)) (a : Admissible Ω) : 3617/5000 < bestRatio Ω :=
  pointwise_trace le_rfl planar_lens a

theorem lower_bounds_above_two
    (finite : ∀ d : ℕ, 3 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d) (high : highChecks) :
    CountingClaim ∧ 3617/5000 ≤ traceConstant := by
  have all (d : ℕ) (hd : 2 ≤ d) : LensEstimate d := by
    rcases hd.eq_or_lt with rfl|h
    · exact planar_lens
    haveI : NeZero d := ⟨by omega⟩
    exact lens_of_checks hd (fun hi => scalar_certificate hd hi (finite d h hi)) (high d)
  exact ⟨counting_of_lenses all,trace_lower_of_lenses all⟩
end PlaneWave
