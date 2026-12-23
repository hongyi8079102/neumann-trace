import Target

noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped NNReal ENNReal
variable {d : ℕ} {Ω : Set (E d)}
set_option maxHeartbeats 1400000

theorem ratio_arithmetic {a b : ℝ} (ha : 0 < a)
    (h : b < a^2 * (5000/3617)) :
    3617/5000 < ENNReal.ofReal (a^2) / ENNReal.ofReal b := by
  have e : ENNReal.ofReal (3617/5000) = 3617/5000 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [← e, ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl ENNReal.ofReal_ne_top),← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos ha)).mpr (by linarith only [h])

/-- The denominator uses the actual kernel on the original probability law.
The auxiliary map cut agrees with the identity almost everywhere. -/
theorem best_of_average (Ω : Set (E d)) [IsProbabilityMeasure (spatial Ω)]
    (w : E d → ℝ≥0) (hw : Measurable w) [IsProbabilityMeasure (weighted w)]
    (supp : ∀ p, w p ≠ 0 → ‖p‖ < 1)
    (avg : (∫ ξ, lensRatio w (ballVol d) ξ ∂law Ω) < 5000/3617) :
    3617/5000 < bestRatio Ω := by
  have hc : ∀ᵐ p ∂weighted w, cut p = p := by
    apply (ae_withDensity_iff hw.coe_nnreal_ennreal).mpr
    exact Filter.Eventually.of_forall fun p hp =>
      if_pos (supp p (fun a => hp (by simp [a]))).le
  have hi : Integrable (fun p => ‖p‖^2) (weighted w) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hc] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [hp,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (cut_norm p) 2
  have tr : (∫ p, deficit p ∂weighted w) = traceWeight w := by
    apply integral_congr_ae
    filter_upwards [hc] with p hp
    simp only [deficit,hp]
  have ht := traceWeight_pos w hw supp
  have hη : traceLaw (weighted w) := ⟨inferInstance,hi,tr.symm ▸ ht⟩
  refine lt_of_lt_of_le ?_ (le_iSup_of_le (weighted w) (le_iSup_of_le hη le_rfl)
    : traceRatio Ω (weighted w) ≤ bestRatio Ω)
  unfold traceRatio
  rw [tr, integral_prod _ (square_integrable (spatial Ω) (weighted w) hi)]
  apply ratio_arithmetic ht
  have e : (∫ p, ∫ q, Complex.normSq (kernel (spatial Ω) p q) ∂weighted w ∂weighted w) =
      ∫ p, ∫ q, Complex.normSq (kernel (spatial Ω) (cut p) (cut q)) ∂weighted w ∂weighted w := by
    apply integral_congr_ae
    filter_upwards [hc] with p hp
    apply integral_congr_ae
    filter_upwards [hc] with q hq
    rw [hp,hq]
  rw [e]
  exact (change_of_variables (spatial Ω) w hw (fun p hp => (supp p hp).le) ht (ballVol d)
    (scale Ω) (div_nonneg measureReal_nonneg (pow_nonneg (by positivity) _))).trans_lt
    (mul_lt_mul_of_pos_left avg (sq_pos_of_pos ht))

theorem trace_lower_of_average
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Ω : Set (E d), Admissible Ω →
      (∫ ξ, lensRatio weight (ballVol d) ξ ∂law Ω) < 5000/3617) :
    3617/5000 ≤ traceConstant := by
  refine le_iInf fun d => le_iInf fun hd => le_iInf fun Ω => le_iInf fun a => ?_
  haveI : NeZero d := ⟨by omega⟩
  haveI : IsProbabilityMeasure (spatial Ω) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (a.1.measure_pos volume a.2.1).ne' a.2.2.1.measure_lt_top.ne
  exact (best_of_average Ω weight (weight_measurable d)
    (fun p hp => (weight_support p hp).trans_le (radius_range d).2) (h d hd Ω a)).le
end PlaneWave
