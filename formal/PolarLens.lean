import PolarSlice

noncomputable section
namespace PlaneWave
open MeasureTheory Real Metric Set
set_option maxHeartbeats 2000000

def axialDepth (d : ℕ) (y t : ℝ) := d/2*(1-t)-y/2
def axialTilt (d : ℕ) (y a : ℝ) := d*√(y/d)*a
def axialKernel (d : ℕ) (y a t : ℝ) :=
  let T := axialDepth d y t
  let j := axialTilt d y a
  (offset d+y+T)^2 * window d (T-j) * window d (T+j)

def axialPower (d : ℕ) (y : ℝ) (j : ℕ) (a t : ℝ) :=
  if |axialTilt d y a| < axialDepth d y t then axialDepth d y t ^ j else 0

theorem polar_lens (m : ℕ) [NeZero m] {y : ℝ} (hy : 0 ≤ y) :
    scalarLens (m+1) y =
      ballVol (m+1) * axialIntegral m (axialKernel (m+1) y) /
        (radius (m+1)^(m+1) * unitMass (m+1)^2) := by
  unfold scalarLens scaledRatio midIntegral
  rw [polar_slice (mid_integrable (axis (m+1) y)) (axialKernel (m+1) y)
    (fun x => axis_kernel hy x)]

theorem polar_cap (m : ℕ) [NeZero m] {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    capMoment (m+1) y j = axialIntegral m (axialPower (m+1) y j) / ballVol (m+1) := by
  have i : IntegrableOn (fun x => (sliceDepth y x)^j) (cap (m+1) y) :=
    on_bounded (cap_bounded _ hy) (by unfold sliceDepth level; fun_prop)
  unfold capMoment
  rw [← integral_indicator (cap_meas _ _)]
  congr 1
  apply polar_slice ((integrable_indicator_iff (cap_meas _ _)).mpr i)
  intro x
  simp only [indicator,cap,mem_setOf_eq,inLens,tilt,sliceDepth,level,axialPower,axialTilt,axialDepth]

theorem cap_at_zero (m : ℕ) [NeZero m] (j : ℕ) :
    capMoment m 0 j = unitMoment m j := by
  have e : cap m 0 = ball (0:E m) 1 := by
    ext x
    simp [cap,inLens,tilt,sliceDepth,level_pos,mem_ball]
  unfold capMoment
  rw [e]
  simp only [sliceDepth,zero_div,sub_zero,ball_moment]
  exact mul_div_cancel_left₀ _ (ball_positive m).ne'
end PlaneWave
