import ModelTransfer
import Dim03
noncomputable section
namespace PlaneWave
open Upper

theorem three_lens : LensEstimate 3 :=
  lens_middle (by decide) (by decide) (Projective.sound (by decide) (by decide) Projective.pass03)

theorem count_three (Ω : Set (E 3)) (a : Admissible Ω) (R : ℝ) (hr : 0 < R) :
    3617/5000 * (weyl Ω * R^3) < (neumannCount Ω R : ℝ) :=
  count_of_lens (by decide) a hr three_lens

theorem trace_three (Ω : Set (E 3)) (a : Admissible Ω) : 3617/5000 < bestRatio Ω :=
  pointwise_trace (by decide) three_lens a

theorem both_above_three
    (finite : ∀ d : ℕ, 4 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d)
    (bands : scalarBands) (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (rad : SoftRadial) (num : witnessBound) : CountingClaim ∧ TraceClaim := by
  unfold scalarBands at bands
  simp only [scalar_band_iff] at bands
  have all (d : ℕ) (hd : 2 ≤ d) : LensEstimate d := by
    by_cases a : d = 2
    · subst d; exact planar_lens
    by_cases b : d = 3
    · subst d; exact three_lens
    haveI : NeZero d := ⟨by omega⟩
    exact lens_of_checks hd (fun hi => scalar_certificate hd hi (finite d (by omega) hi))
      (high_of_bands bands d)
  exact ⟨counting_of_lenses all,trace_lower_of_lenses all,
    ceiling_of_transfer (transfer_of_models geo rad) num⟩
end PlaneWave
