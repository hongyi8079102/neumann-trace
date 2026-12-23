import SquareWitness
import Three

noncomputable section
namespace PlaneWave
open Upper

def rowIdentity (s p q r t : ℝ) : Prop :=
  ∃ w : RowWitness, ∀ u : ℝ, 0 ≤ u → ∀ e,
    commonDen u * gapRow s u (rationalGaussian s u e) p q r t = rowSum w u e

def rowIdentities (x y s : ℝ) : Prop :=
  let l := x/1000
  let h := y/1000
  let F := rowIdentity s
  F l (l^2) (l^3) (l^4) ∧
  F ((3*l+h)/4) ((l^2+l*h)/2) ((l^3+3*l^2*h)/4) (l^3*h) ∧
  F ((l+h)/2) ((l^2+4*l*h+h^2)/6) ((l^2*h+l*h^2)/2) (l^2*h^2) ∧
  F ((l+3*h)/4) ((l*h+h^2)/2) ((3*l*h^2+h^3)/4) (l*h^3) ∧
  F h (h^2) (h^3) (h^4)

theorem band_of_identities {x y s : ℝ} (t : rowIdentities x y s) : rationalBand x y s := by
  intro u hu e he
  have claim {p q r v : ℝ} (f : rowIdentity s p q r v) :
      0 < gapRow s u (rationalGaussian s u e) p q r v := by
    obtain ⟨w,h⟩ := f
    exact pos_of_mul_pos_right ((h u hu e).symm ▸ row_pos w hu he) (common_pos hu).le
  obtain ⟨a,b,c,d,f⟩ := t
  exact ⟨claim a,claim b,claim c,claim d,claim f⟩

def globalIdentities : Prop :=
  rowIdentities 0 5 0.23304 ∧ rowIdentities 5 13 0.23367 ∧
  rowIdentities 13 21 0.23436 ∧ rowIdentities 21 24 0.23493

theorem scalar_of_identities (h : globalIdentities) : scalarBands := by
  obtain ⟨a,b,c,d⟩ := h
  exact scalar_of_rows ⟨band_of_identities a,band_of_identities b,
    band_of_identities c,band_of_identities d⟩

theorem high_count_of_identities (h : globalIdentities) {d : ℕ} (hd : 42 ≤ d)
    {Ω : Set (E d)} (a : Admissible Ω) {R : ℝ} (hr : 0 < R) :
    3617/5000 * (weyl Ω * R^d) < (neumannCount Ω R : ℝ) := by
  have t := scalar_of_identities h
  unfold scalarBands at t
  simp only [scalar_band_iff] at t
  haveI : NeZero d := ⟨by omega⟩
  exact count_of_lens (by omega) a hr (lens_of_checks (by omega) (fun _ => by omega)
    (fun _ => high_of_bands t d hd))

theorem both_of_global
    (finite : ∀ d : ℕ, 4 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d)
    (high : globalIdentities) (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (rad : SoftRadial) (num : witnessBound) : CountingClaim ∧ TraceClaim :=
  both_above_three finite (scalar_of_identities high) geo rad num
end PlaneWave
