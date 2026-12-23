import Rescale
import Arbitrary
import Mathlib.MeasureTheory.Function.L2Space

/-! The weak form has no boundary condition on its domain. Only the
distributional test functions have compact support inside Ω. -/
noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped ContDiff ENNReal
variable {d : ℕ}

abbrev State (Ω : Set (E d)) := Lp ℂ 2 (volume.restrict Ω)
abbrev Coeff (n : ℕ) := Fin n → ℂ

def WeakGradient (Ω : Set (E d)) (u : State Ω) (g : Fin d → State Ω) : Prop :=
  ∀ (φ : E d → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ j, (∫ x in Ω, u x * partialD φ x j) = -∫ x in Ω, g j x * φ x

def dirichlet {Ω : Set (E d)} (g : Fin d → State Ω) : ℝ := ∑ j, ‖g j‖^2

def CompactH1 (Ω : Set (E d)) : Prop :=
  ∀ M : ℝ, IsCompact (closure {u : State Ω | ∃ g, WeakGradient Ω u g ∧
    ‖u‖^2 + dirichlet g ≤ M})

def Admissible (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ CompactH1 Ω

/-- Uniform Rayleigh bounds on an n-dimensional subspace of the full weak H¹. -/
def RayleighBound (Ω : Set (E d)) (n : ℕ) (b : ℝ) : Prop :=
  ∃ (T : Coeff n →ₗ[ℂ] State Ω) (G : Fin d → Coeff n →ₗ[ℂ] State Ω),
    (∀ z, WeakGradient Ω (T z) (fun j => G j z)) ∧
    ∀ z, z ≠ 0 → T z ≠ 0 ∧ dirichlet (fun j => G j z) ≤ b * ‖T z‖^2

/-- Zero-based Courant–Fischer levels. Infimum over subspaces of dimension > k. -/
def neumannLevel (Ω : Set (E d)) (k : ℕ) : ℝ≥0∞ :=
  sInf {a | ∃ (n : ℕ) (b : ℝ), k < n ∧ RayleighBound Ω n b ∧ a = ENNReal.ofReal b}

def below (Ω : Set (E d)) (R : ℝ) := {k | neumannLevel Ω k < ENNReal.ofReal (R^2)}
def neumannCount (Ω : Set (E d)) (R : ℝ) := (below Ω R).ncard

def CountingClaim : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ Ω : Set (E d), Admissible Ω →
  ∀ R : ℝ, 0 < R → 3617/5000 * (weyl Ω * R^d) < (neumannCount Ω R : ℝ)

/-- Kernel integrals at the rescaled unit threshold. -/
def traceLaw (η : Measure (E d)) : Prop :=
  IsFiniteMeasure η ∧ Integrable (fun p => ‖p‖^2) η ∧ 0 < ∫ p, deficit p ∂η

def traceRatio (Ω : Set (E d)) (η : Measure (E d)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ p, deficit p ∂η)^2) /
    ENNReal.ofReal (weyl Ω * ∫ z, Complex.normSq (kernel (spatial Ω) z.1 z.2) ∂η.prod η)

def bestRatio (Ω : Set (E d)) : ℝ≥0∞ := ⨆ η, ⨆ _ : traceLaw η, traceRatio Ω η
def traceConstant : ℝ≥0∞ :=
  ⨅ (d : ℕ) (_ : 2 ≤ d) (Ω : Set (E d)) (_ : Admissible Ω), bestRatio Ω

def TraceClaim : Prop := 3617/5000 ≤ traceConstant ∧ traceConstant < 3663/5000
end PlaneWave
