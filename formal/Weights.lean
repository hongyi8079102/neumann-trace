import Domain

/- The paper's two radial profiles, with the normalization used by finite sampling. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real Metric
open scoped NNReal ENNReal
variable {d : ℕ}
set_option maxHeartbeats 1500000

def offset (d : ℕ) : ℝ :=
  if d ≤ 32 then 0.276 + 0.19/d else if d ≤ 41 then 0.27515 + 0.196/d
  else if (1000:ℝ)/d ≤ 5 then 0.23304 else if (1000:ℝ)/d ≤ 13 then 0.23367
  else if (1000:ℝ)/d ≤ 21 then 0.23436 else 0.23493

def radius (d : ℕ) := (√(1 + 2*offset d/d))⁻¹
def depth (p : E d) := (d:ℝ)/2 * (1-‖p‖^2/(radius d)^2)
def profile (d : ℕ) (t : ℝ) :=
  if d ≤ 41 then exp (-(if d ≤ 32 then 0.782+0.52/(d:ℝ) else 0.7814+0.562/(d:ℝ))*t)
  else (exp (-0.93*t)+0.028)*(1-exp (-13.25*t))
def raw (p : E d) :=
  (ball (0 : E d) (radius d)).indicator (fun q => profile d (depth q)) p
def weight (p : E d) := (raw p / ∫ q : E d, raw q).toNNReal

theorem radius_range (d : ℕ) : 0 < radius d ∧ radius d ≤ 1 := by
  have h : 0 < offset d := by unfold offset; split_ifs <;> positivity
  have a : 1 ≤ 1+2*offset d/d := le_add_of_nonneg_right (by positivity)
  unfold radius
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt a)⟩

theorem profile_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < profile d t := by
  unfold profile
  split
  · exact exp_pos _
  · exact mul_pos (by positivity) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

theorem raw_data (d : ℕ) [NeZero d] :
    Measurable (raw (d:=d)) ∧ Integrable (raw (d:=d)) ∧ (∀ p : E d, 0 ≤ raw p) ∧
    0 < ∫ p : E d, raw p := by
  let B := ball (0:E d) (radius d)
  have c : Continuous (fun p : E d => profile d (depth p)) := by
    unfold profile depth
    split_ifs <;> fun_prop
  have i : Integrable (raw (d:=d)) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall)
  have pos (p : E d) (hp : p ∈ B) : 0 < raw p := by
    unfold raw
    rw [Set.indicator_of_mem hp]
    apply profile_pos
    have u : ‖p‖ < radius d := by simpa [B,mem_ball] using hp
    have e : ‖p‖^2 < radius d ^ 2 := by nlinarith [norm_nonneg p]
    have a : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by have := (radius_range d).1; positivity)).mpr e))
  have nn (p : E d) : 0 ≤ raw p := by
    by_cases h : p ∈ B
    · exact (pos p h).le
    · unfold raw
      rw [Set.indicator_of_notMem h]
  refine ⟨c.measurable.indicator measurableSet_ball,i,nn,?_⟩
  rw [integral_pos_iff_support_of_nonneg nn i]
  exact lt_of_lt_of_le (measure_ball_pos volume 0 (radius_range d).1)
    (measure_mono fun p hp => (pos p hp).ne')

theorem weight_measurable (d : ℕ) [NeZero d] : Measurable (weight (d:=d)) :=
  ((raw_data d).1.div_const _).real_toNNReal

instance weight_probability (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (weighted (weight (d:=d))) := by
  obtain ⟨_,i,nn,p⟩ := raw_data d
  have e (x : E d) : (weight x : ℝ≥0∞) = ENNReal.ofReal (raw x / ∫ q : E d, raw q) := by
    rw [ENNReal.coe_nnreal_eq,weight,Real.coe_toNNReal _ (div_nonneg (nn x) p.le)]
  constructor
  unfold weighted
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (i.div_const _)
    (Filter.Eventually.of_forall fun x => div_nonneg (nn x) p.le), integral_div,
    div_self p.ne', ENNReal.ofReal_one]

theorem weight_support (p : E d) (hp : weight p ≠ 0) : ‖p‖ < radius d := by
  by_contra h
  have u : p ∉ ball (0:E d) (radius d) := by simpa [mem_ball] using h
  exact hp (by simp [weight,raw,u])

theorem empty_lens (ξ : E d) (h : 2 * radius d ≤ ‖ξ‖) :
    lensRatio weight (ballVol d) ξ = 0 := by
  have e (p : E d) : weight p = 0 ∨ weight (p-ξ) = 0 := by
    by_contra! he
    have b := norm_sub_le p (p-ξ)
    rw [sub_sub_cancel] at b
    linarith [weight_support _ he.1,weight_support _ he.2]
  unfold lensRatio lens
  have j (p : E d) : (weight p:ℝ)*(weight (p-ξ):ℝ) = 0 := by
    rcases e p with t|t <;> simp [t]
  simp [j]
end PlaneWave
