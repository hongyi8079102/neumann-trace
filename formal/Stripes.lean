import CovStability
import Taper
import StripeSeries

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000


open scoped Topology

/-- Only spatial overlap data. No frequency measure enters this construction. -/
structure Stripes (d : ℕ) where
  domain : ℕ → Set (E d)
  box : ℕ → Set (E d)
  tile : ℕ → Set (E d)
  R : ℕ → ℝ
  B : ℝ
  b0 : 0 ≤ B
  ok : ∀ n, Admissible (domain n)
  big : ∀ n, Admissible (box n)
  small : ∀ n, Admissible (tile n)
  ds : ∀ n, fits (domain n) (R n)
  bs : ∀ n, fits (box n) (R n)
  ts : ∀ n, fits (tile n) (R n)
  ratio : ∀ n, volume.real (Metric.ball (0:E d) (2*R n)) ≤ B * volume.real (domain n)
  base : ∀ x, Tendsto (fun n => covariogram (box n) x) atTop (𝓝 1)
  edge : ∀ x, Tendsto (fun n => covariogram (tile n) x) atTop (𝓝 1)
  gap : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x,
    |covariogram (domain n) x - (12/25 * covariogram (box n) x +
      taper (tile n) stripeCorr x)| ≤ δ

theorem stripes_at [NeZero d] (w : Stripes d) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ n, (∀ x, |covariogram (w.domain n) x - (12/25 * covariogram (w.box n) x +
      taper (w.tile n) stripeCorr x)| ≤ δ) ∧
      (∫ x, |taper (w.tile n) stripeCorr x - stripeCorr x|) ≤ δ ∧
      (∫ x, |taper (w.box n) (damp a) x - damp a x|) ≤ δ := by
  have t := taper_limit w.small w.ts w.edge stripe_int
  have b := taper_limit w.big w.bs w.base (damp_int ha)
  obtain ⟨n,h,u,v⟩ := ((w.gap δ hδ).and
    ((t.eventually (gt_mem_nhds hδ)).and (b.eventually (gt_mem_nhds hδ)))).exists
  exact ⟨n,h,le_of_lt u,le_of_lt v⟩

end PlaneWave
