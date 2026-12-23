import Stripes
import BaseHeat

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000


/-- At fixed dimension a single domain works even for measures chosen after it. -/
theorem uniform_model [NeZero d] (w : Stripes d) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ Ω : Set (E d), Admissible Ω ∧
      ∀ μ : Measure (E d), IsProbabilityMeasure μ → (∀ᵐ p ∂μ, ‖p‖ < 1) →
        clipEnergy Ω μ ≤ 2 → softEnergy μ a ≤ clipEnergy Ω μ + ε := by
  obtain ⟨A,hA,uniform⟩ := clip_uniform d
  obtain ⟨C,hC,stable⟩ := cov_stability d
  have hb := w.b0
  have hs := covScale_nonneg d
  let L := 1 + 2*C*w.B + covScale d * (1+A)
  have hl : 0 < L := by unfold L; positivity
  let δ := ε / L
  have hd : 0 < δ := div_pos he hl
  obtain ⟨n,g,u,v⟩ := stripes_at w ha hd
  refine ⟨w.domain n,w.ok n,?_⟩
  intro μ hm supp bound
  have i : Integrable clipK (μ.prod μ) := pair_integrable supp clipped_cont
  have j := taper_int (w.small n) (w.ts n) stripe_int
  have k := (cov_int (w.big n) (w.bs n)).const_mul (12/25:ℝ)
  let F := (12/25:ℝ) • covariogram (w.box n) + taper (w.tile n) stripeCorr
  have z (x : E d) (hx : w.R n ≤ ‖x‖) : F x = 0 := by
    simp [F,taper,cov_zero (w.big n) (w.bs n) hx,cov_zero (w.small n) (w.ts n) hx]
  have e := stable _ μ F _ _ δ (w.ok n) hm supp (w.ds n) (w.ratio n) (k.add j) z hd.le g
  have m := (abs_le.mp (e.trans (mul_le_mul_of_nonneg_left bound (by positivity)))).1
  have p := (abs_le.mp ((model_gap i j stripe_int (uniform μ hm supp)).trans
    (mul_le_mul_of_nonneg_left u (mul_nonneg hs hA)))).1
  have b := base_heat (w.big n) (w.bs n) supp ha v
  have l : δ * L = ε := div_mul_cancel₀ ε hl.ne'
  unfold L at l
  unfold F at m
  rw [model_add i (F:=(12/25:ℝ) • covariogram (w.box n)) k j,model_smul] at m
  unfold softEnergy
  linarith only [m,p,b,l,three_lower supp,hd,mul_nonneg hs hd.le]

end PlaneWave
