import HeatRegularity
import ResidualLimit
import MeanLimit
import TraceComparison
import Mathlib.Algebra.QuadraticDiscriminant

/- The domain and the frequency law here are precisely those of Counting.
The dummy real parameter b tests the discriminant and is independent of beta d. -/
noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped Pointwise
variable {d : ℕ} {Ω : Set (E d)}
set_option maxHeartbeats 2000000

theorem heat_moment_bound (ho : IsOpen Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) :
    8/9*(moment Ω lam a 1)^2 ≤ (1-moment Ω lam a 0)*moment Ω lam a 2 := by
  have h0 := (ho.measure_pos volume hne).ne'
  have hf : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hv : 0 < volume.real Ω := ENNReal.toReal_pos h0 hf
  have p : Profile (heatProfile Ω lam a) :=
    (blur_mass _ (indicator_profile ho.measurableSet hf)).1
  have df := heat_differentiable ho.measurableSet hb hl ha
  have dual (b : ℝ) : 0 ≤ (1-moment Ω lam a 0)*(b*b) +
      (-2*moment Ω lam a 1)*b + 9/8*moment Ω lam a 2 := by
    have h := residual_fatou p df lam b _ (fun t => (integrated_mean ho h0 hf hl ha b t).1)
      (mean_limit ho h0 hf hl ha b)
    unfold deficitMass at h
    rw [heat_deficit ho h0 hf hl ha] at h
    apply nonneg_of_mul_nonneg_left _ hv
    linarith only [h]
  have q := discrim_le_zero dual
  unfold discrim at q
  linarith only [q]

theorem heat_estimate (hd : 2 ≤ d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) : HeatEstimate Ω := by
  haveI : NeZero d := ⟨by omega⟩
  refine heat_moment_bound ho hne hb (scale_pos d) (a:=tau d + delta d) ?_
  unfold tau delta
  split_ifs <;> positivity

theorem count_of_lens (hd : 2 ≤ d) (a : Admissible Ω) {R : ℝ} (hr : 0 < R)
    (inside : LensEstimate d) :
    3617/5000 * (weyl Ω * R^d) < (neumannCount Ω R : ℝ) :=
  count_of_estimates hd a hr
    (heat_estimate hd (a.1.smul₀ hr.ne') a.2.1.smul_set (a.2.2.1.smul₀ R)) inside

theorem counting_of_lenses (inside : ∀ d, 2 ≤ d → LensEstimate d) : CountingClaim :=
  fun d hd _ a _ hr => count_of_lens hd a hr (inside d hd)

theorem trace_lower_of_lenses (inside : ∀ d, 2 ≤ d → LensEstimate d) :
    3617/5000 ≤ traceConstant :=
  trace_lower_of_estimates (fun _ hd _ a => heat_estimate hd a.1 a.2.1 a.2.2.1) inside
end PlaneWave
