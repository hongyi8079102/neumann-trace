import FourierLaw
import Projection
import Moments
import Weights

/- The two analytic inequalities still needed for the trial family are written
out with the parameters and density of the manuscript. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real SP24
open scoped NNReal
set_option maxHeartbeats 2000000
variable {d : ℕ}

def frequencyScale (d : ℕ) : ℝ := d/(4*(radius d)^2)
def tau (d : ℕ) : ℝ :=
  if d ≤ 32 then 9/80+0.18/(d:ℝ) else if d ≤ 41 then 109/1000 else 2143/20000
def mix (d : ℕ) : ℝ := if d ≤ 32 then 99/500 else if d ≤ 41 then 11/50 else 213/1000
def beta (d : ℕ) : ℝ := if d ≤ 32 then 1/2 else if d ≤ 41 then 251/500 else 4857/10000
def delta (d : ℕ) : ℝ := if d ≤ 32 then 223/2000 else if d ≤ 41 then 29/250 else 11/100

def envelope (ξ : E d) :=
  let y := radial (frequencyScale d) ξ
  exp (-tau d * y) * Envelope.H (mix d) (beta d) (delta d) (tau d) y

theorem scale_pos (d : ℕ) [NeZero d] : 0 < frequencyScale d := by
  have := (radius_range d).1
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold frequencyScale
  positivity

theorem envelope_pos [NeZero d] (ξ : E d) : 0 < envelope ξ := by
  have hy : 0 ≤ radial (frequencyScale d) ξ := mul_nonneg (scale_pos d).le (sq_nonneg _)
  apply mul_pos (exp_pos _)
  unfold mix beta delta tau
  split_ifs
  · exact Envelope.row0 hy (le_add_of_nonneg_right (by positivity))
  · exact Envelope.row1 hy le_rfl
  · exact Envelope.row2 hy le_rfl

def heatMoment (Ω : Set (E d)) := moment Ω (frequencyScale d) (tau d + delta d)

/-- Section 4, unit threshold. The residual hypotheses are the heat inequality
and the comparison *inside* the lens. The frequency law, Gaussian projections,
weight normalization, all moments and the empty-lens case are derived here. -/
theorem open_average (hd : 2 ≤ d) (Ω : Set (E d)) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : volume Ω ≠ ⊤)
    (heat : 8/9 * (heatMoment Ω 1)^2 ≤ (1-heatMoment Ω 0)*heatMoment Ω 2)
    (inside : ∀ ξ : E d, ‖ξ‖ < 2*radius d →
      lensRatio weight (ballVol d) ξ < 5000/3617 * envelope ξ) :
    (∫ ξ, lensRatio weight (ballVol d) ξ ∂law Ω) < 5000/3617 := by
  haveI : NeZero d := ⟨by omega⟩
  have h0 := (ho.measure_pos volume hne).ne'
  have one := fourier_overlap Ω ho h0 hf
  haveI := spectrum_probability Ω ho.measurableSet h0 hf one
  have hl := scale_pos d
  have ht : 0 < tau d := by unfold tau; split_ifs <;> positivity
  have ha : 0 < tau d + delta d := by unfold delta; split_ifs <;> positivity
  have hm : 0 ≤ mix d ∧ mix d ≤ 1 := by unfold mix; split_ifs <;> norm_num
  let v := (2*tau d*frequencyScale d).toNNReal
  let u := fun ξ : E d => √(6*tau d*radial (frequencyScale d) ξ)
  have gauss (ξ : E d) : (isotropic d v).map (angle ξ) =
      ProbabilityTheory.gaussianReal 0 ((u ξ)^2/3).toNNReal := by
    rw [isotropic_projection]
    unfold v u radial
    rw [Real.coe_toNNReal _ (by positivity),Real.sq_sqrt (by positivity)]
    congr 2
    ring
  obtain ⟨i,e⟩ := heat_integral Ω hl ha (beta d)
  refine weighted_average Ω ho.measurableSet h0 hf weight (weight_measurable d)
    (isotropic d v) u (by unfold u radial; fun_prop) gauss one _ i (mix d) (beta d)
    hm.1 hm.2 _ _ _ (second_pos Ω hl ha) heat e ?_
  intro ξ
  unfold u
  rw [← envelope_eq hl ht]
  change lensRatio weight (ballVol d) ξ < 5000/3617 * envelope ξ
  rcases lt_or_ge ‖ξ‖ (2*radius d) with h|h
  · exact inside ξ h
  · rw [empty_lens ξ h]
    exact mul_pos (by norm_num) (envelope_pos ξ)

theorem open_trials (hd : 2 ≤ d) (Ω : Set (E d)) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : volume Ω ≠ ⊤)
    (heat : 8/9 * (heatMoment Ω 1)^2 ≤ (1-heatMoment Ω 0)*heatMoment Ω 2)
    (inside : ∀ ξ : E d, ‖ξ‖ < 2*radius d →
      lensRatio weight (ballVol d) ξ < 5000/3617 * envelope ξ) :
    ∃ s : ℕ, 3617/5000 * weyl Ω < s ∧ PositiveSpace Ω s := by
  haveI : NeZero d := ⟨by omega⟩
  exact positive_of_average Ω (ho.measure_pos volume hne).ne' hf weight (weight_measurable d)
    (fun p hp => (weight_support p hp).trans_le (radius_range d).2)
    (open_average hd Ω ho hne hf heat inside)
end PlaneWave
