import HighClosed

noncomputable section
namespace PlaneWave
open Upper
theorem lenses_of_polynomials (m : middleAlgebra) (d : ℕ) (hd : 2 ≤ d) : LensEstimate d := by
  by_cases a : d = 2
  · subst d; exact planar_lens
  by_cases b : d = 3
  · subst d; exact three_lens
  by_cases c : d ≤ 41
  · haveI : NeZero d := ⟨by omega⟩
    exact lens_middle hd c (m d (by omega) c)
  exact lens_high (by omega)

theorem lower_of_polynomials (m : middleAlgebra) :
    CountingClaim ∧ 3617/5000 ≤ traceConstant :=
  ⟨counting_of_lenses (lenses_of_polynomials m),trace_lower_of_lenses (lenses_of_polynomials m)⟩

theorem both_of_polynomials (m : middleAlgebra) (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (rad : SoftRadial) (num : witnessBound) : CountingClaim ∧ TraceClaim := by
  obtain ⟨count,lower⟩ := lower_of_polynomials m
  exact ⟨count,lower,ceiling_of_transfer (transfer_of_models geo rad) num⟩

end PlaneWave
