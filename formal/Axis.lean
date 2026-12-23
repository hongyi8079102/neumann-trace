import ScaledLens
import Shell

noncomputable section
namespace PlaneWave
open MeasureTheory Metric Real Filter
open scoped RealInnerProductSpace
variable {d : ℕ} [NeZero d]
set_option maxHeartbeats 2000000

def axis (d : ℕ) [NeZero d] (y : ℝ) : E d := EuclideanSpace.single 0 (√(y/d))
def scalarLens (d : ℕ) [NeZero d] (y : ℝ) := scaledRatio (axis d y)
def sliceDepth (y : ℝ) (x : E d) := level x - y/2
def tilt (y : ℝ) (x : E d) := d*√(y/d)*x 0
def inLens (y : ℝ) (x : E d) : Prop := |tilt y x| < sliceDepth y x

theorem axis_length (d : ℕ) [NeZero d] {y : ℝ} (hy : 0 ≤ y) :
    midY (axis d y) = y := by
  have := dim_pos d
  rw [midY,axis,EuclideanSpace.norm_single,Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity),
    mul_div_cancel₀ _ this.ne']

theorem rank_one (h : E d) : scaledRatio h = scalarLens d (midY h) := by
  have a := dim_pos d
  have e : ‖h‖ = ‖axis d (midY h)‖ := by
    simp only [axis,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg h),
      midY,mul_div_cancel_left₀ _ a.ne',sqrt_sq (norm_nonneg _)]
  unfold scalarLens
  exact (ratio_isometry h (Submodule.reflection (ℝ ∙ (h-axis d (midY h)))ᗮ)).symm.trans
    (congrArg scaledRatio (Submodule.reflection_sub e))

theorem lens_radial (ξ : E d) :
    lensRatio weight (ballVol d) ξ = scalarLens d (radial (frequencyScale d) ξ) := by
  rw [ratio_scale,rank_one,shift_y]

theorem axis_kernel {y : ℝ} (hy : 0 ≤ y) (x : E d) :
    midKernel (axis d y) x = (offset d+y+sliceDepth y x)^2 *
      window d (sliceDepth y x - tilt y x) * window d (sliceDepth y x + tilt y x) := by
  have h : (d:ℝ)*⟪axis d y,x⟫ = tilt y x := by
    rw [axis,EuclideanSpace.inner_single_left,tilt]
    simp [mul_assoc]
  unfold midKernel unitWeight
  rw [(levels _ _).1,(levels _ _).2,h,midDepth,axis_length d hy]
  rfl

theorem in_lens_mono {y v : ℝ} (hv : y ≤ v) (x : E d)
    (p : inLens v x) : inLens y x := by
  have h : |tilt y x| ≤ |tilt v x| := by
    unfold tilt
    simp only [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (div_le_div_of_nonneg_right hv (dim_pos d).le)) (abs_nonneg _)) (abs_nonneg _)
  exact h.trans_lt (p.trans_le (show sliceDepth v x ≤ sliceDepth y x by
    unfold sliceDepth; linarith))

theorem mid_integrable (h : E d) : Integrable (midKernel h) := by
  let B := {x : E d | ‖x+h‖ < 1 ∧ ‖x-h‖ < 1}
  have m : MeasurableSet B := by
    change MeasurableSet ({x : E d | ‖x+h‖ < 1} ∩ {x : E d | ‖x-h‖ < 1})
    apply MeasurableSet.inter <;> apply measurableSet_lt <;> fun_prop
  have s : B ⊆ closedBall (0:E d) (1+‖h‖) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have j := norm_sub_le (x+h) h
    rw [add_sub_cancel_right] at j
    exact j.trans (add_le_add hx.1.le le_rfl)
  let f := fun x => (offset d + midY h + midDepth h x)^2 *
    profile d (level (x+h)) * profile d (level (x-h))
  have c : Continuous f := by unfold f profile midDepth level; split_ifs <;> fun_prop
  have e : midKernel h = B.indicator f := by
    funext x
    by_cases a : ‖x+h‖ < 1 <;> by_cases b : ‖x-h‖ < 1 <;>
      simp [B,f,midKernel,unitWeight,window,level_pos,a,b,Set.indicator]
  rw [e]
  exact (integrable_indicator_iff m).mpr
    ((c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set s)
end PlaneWave
