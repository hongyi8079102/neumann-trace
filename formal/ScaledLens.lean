import Midpoint

noncomputable section
namespace PlaneWave
open MeasureTheory Metric Real Filter
open scoped RealInnerProductSpace NNReal
set_option maxHeartbeats 2200000
variable {d : ℕ}

def scaledRatio (h : E d) :=
  ballVol d * midIntegral h / ((radius d)^d * (unitMass d)^2)

theorem dilation (f : E d → ℝ) {r : ℝ} (hr : 0 < r) (b : E d) :
    (∫ p, f p) = r^d * ∫ x, f (r • x + b) := by
  have h := (volume : Measure (E d)).integral_comp_smul_of_nonneg
    (fun p => f (p+b)) r (hR:=hr.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul,integral_add_right_eq_self] at h
  rw [h,mul_inv_cancel_left₀ (by positivity)]

theorem weight_scale [NeZero d] (x : E d) :
    (weight (radius d • x):ℝ) = unitWeight x / ∫ p : E d, raw p := by
  obtain ⟨_,_,nn,h⟩ := raw_data d
  rw [weight,Real.coe_toNNReal _ (div_nonneg (nn _) h.le),unit_weight_raw]

theorem trace_scale (d : ℕ) [NeZero d] :
    traceWeight (weight (d:=d)) = (radius d)^d * (jac d/(∫ p : E d, raw p) * unitMass d) := by
  unfold traceWeight weighted
  rw [integral_withDensity_eq_integral_smul (weight_measurable d)]
  simp only [NNReal.smul_def,smul_eq_mul]
  rw [dilation _ (radius_range d).1 0]
  unfold unitMass
  rw [← integral_const_mul (jac d/(∫ p : E d, raw p))]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [add_zero]
  have h : (weight (radius d • x):ℝ)*(1-‖cut (radius d • x)‖^2) =
      (weight (radius d • x):ℝ)*(1-‖radius d • x‖^2) := by
    by_cases hx : weight (radius d • x) = 0
    · simp [hx]
    rw [cut,if_pos ((weight_support _ hx).le.trans (radius_range d).2)]
  rw [h,weight_scale,deficit_unit]
  ring

theorem lens_scale [NeZero d] (h : E d) :
    lens weight ((2*radius d) • h) =
      (radius d)^d * ((jac d/(∫ p : E d, raw p))^2 * midIntegral h) := by
  unfold lens midIntegral
  rw [dilation _ (radius_range d).1 (radius d • h),← integral_const_mul ((jac d/(∫ p : E d, raw p))^2)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  have e : radius d • x + radius d • h - (2*radius d) • h = radius d • (x-h) := by
    rw [mul_smul,two_smul,smul_sub]; abel
  rw [e,← smul_add,weight_scale,weight_scale,midpoint_factor]
  unfold midKernel
  ring

theorem ratio_scale [NeZero d] (ξ : E d) :
    lensRatio weight (ballVol d) ξ = scaledRatio (halfShift ξ) := by
  have r := (radius_range d).1
  have a := dim_pos d
  have c : 0 < jac d / (∫ p : E d, raw p) := div_pos (by unfold jac; positivity) (raw_data d).2.2.2
  have e := lens_scale (halfShift ξ)
  rw [shift_scale] at e
  unfold lensRatio scaledRatio
  rw [trace_scale,e]
  generalize jac d / (∫ p : E d, raw p) = C at c ⊢
  by_cases m : unitMass d = 0
  · simp [m]
  field_simp; ring

theorem ratio_isometry (h : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    scaledRatio (U h) = scaledRatio h := by
  have j (x : E d) : midKernel (U h) (U x) = midKernel h x := by
    simp [midKernel,midY,midDepth,unitWeight,level,← map_add,← map_sub]
  have e := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (midKernel (U h))
  simp_rw [j] at e
  unfold scaledRatio midIntegral
  rw [e]
end PlaneWave
