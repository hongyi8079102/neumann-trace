import Axis
import Enclosure

noncomputable section
namespace PlaneWave
open Real MeasureTheory Filter Set
set_option maxHeartbeats 2400000
variable {d : ℕ} [NeZero d]

def decay (d : ℕ) := if d ≤ 32 then 0.782+0.52/(d:ℝ) else 0.7814+0.562/(d:ℝ)
def cap (d : ℕ) [NeZero d] (y : ℝ) := {x : E d | inLens y x}
def growth (d : ℕ) (y h : ℝ) := exp (decay d*h) * (1+h/(2*(offset d+y)))^2

theorem cap_meas (d : ℕ) [NeZero d] (y : ℝ) : MeasurableSet (cap d y) := by
  unfold cap inLens tilt sliceDepth level
  apply measurableSet_lt <;> fun_prop

theorem finite_shape (hd : d ≤ 41) {y : ℝ} (hy : 0 ≤ y) (x : E d) :
    midKernel (axis d y) x = (cap d y).indicator
      (fun z => (offset d+y+sliceDepth y z)^2 * exp (-2*decay d*sliceDepth y z)) x := by
  rw [axis_kernel hy]
  by_cases hx : x ∈ cap d y
  · rw [indicator_of_mem hx]
    obtain ⟨a,b⟩ := abs_lt.mp (show |tilt y x| < sliceDepth y x from hx)
    unfold window profile
    rw [if_pos (by linarith : 0 < sliceDepth y x - tilt y x),
        if_pos (by linarith : 0 < sliceDepth y x + tilt y x),if_pos hd,if_pos hd,
        mul_assoc,← exp_add]
    unfold decay
    ring_nf
  · rw [indicator_of_notMem hx]
    have k : ¬ |tilt y x| < sliceDepth y x := hx
    rw [abs_lt] at k
    unfold window
    by_cases a : 0 < sliceDepth y x - tilt y x
    · rw [if_neg (show ¬0 < sliceDepth y x + tilt y x from fun h =>
        k ⟨by linarith,by linarith⟩),mul_zero]
    rw [if_neg a,mul_zero,zero_mul]

theorem growth_nonneg (d : ℕ) (y h : ℝ) : 0 ≤ growth d y h := by unfold growth; positivity

theorem growth_point (hd : d ≤ 41) {y v h : ℝ} (hy : 0 ≤ y) (hv : y ≤ v)
    (he : v ≤ y+h) (x : E d) :
    midKernel (axis d v) x ≤ growth d y h * midKernel (axis d y) x := by
  by_cases m : x ∈ cap d v
  · have n : x ∈ cap d y := in_lens_mono hv x m
    have a := (abs_nonneg _).trans_lt (show |tilt y x| < sliceDepth y x from n)
    have b := (abs_nonneg _).trans_lt (show |tilt v x| < sliceDepth v x from m)
    rw [finite_shape hd (hy.trans hv),finite_shape hd hy,indicator_of_mem m,indicator_of_mem n]
    have s : 0 < offset d := by unfold offset; split_ifs <;> positivity
    have g : 0 ≤ decay d := by unfold decay; split_ifs <;> positivity
    have p : 0 ≤ h := by linarith
    have k : offset d+v+sliceDepth v x ≤
        (1+h/(2*(offset d+y)))*(offset d+y+sliceDepth y x) := by
      rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      have e : sliceDepth v x = sliceDepth y x - (v-y)/2 := by unfold sliceDepth; ring
      rw [e]
      nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ offset d+y by positivity),
        mul_nonneg p a.le]
    have l : exp (-2*decay d*sliceDepth v x) ≤ exp (decay d*h)*exp (-2*decay d*sliceDepth y x) := by
      rw [← exp_add,exp_le_exp]
      unfold sliceDepth
      linarith only [mul_le_mul_of_nonneg_left he g]
    refine (mul_le_mul (pow_le_pow_left₀ (by linarith) k 2) l (exp_pos _).le
      (sq_nonneg _)).trans ?_
    exact le_of_eq (by unfold growth; ring)
  rw [finite_shape hd (hy.trans hv),indicator_of_notMem m]
  exact mul_nonneg (growth_nonneg _ _ _) (mid_nonneg _ _)

theorem growth_integral (hd : d ≤ 41) {y v h : ℝ} (hy : 0 ≤ y) (hv : y ≤ v)
    (he : v ≤ y+h) :
    scalarLens d v ≤ growth d y h * scalarLens d y := by
  have q := integral_mono (mid_integrable (axis d v))
    ((mid_integrable (axis d y)).const_mul (growth d y h)) (growth_point hd hy hv he)
  rw [integral_const_mul] at q
  unfold scalarLens scaledRatio midIntegral
  rw [← mul_div_assoc, mul_left_comm (growth d y h)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (ball_positive d).le)
    (mul_nonneg (pow_nonneg (radius_range d).1.le d) (sq_nonneg _))

theorem finite_cover (hd : d ≤ 41) {y v h : ℝ} (hy : 0 ≤ y) (hv : y ≤ v)
    (he : v ≤ y+h) :
    exp (tau d*v) * scalarLens d v ≤ exp (tau d*y) * scalarLens d y *
      exp ((tau d+decay d)*h) * (1+h/(2*(offset d+y)))^2 := by
  have a : 0 ≤ tau d := by unfold tau; split_ifs <;> positivity
  have e := mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he a))
    (growth_integral hd hy hv he) (show 0 ≤ scalarLens d v from div_nonneg
      (mul_nonneg (ball_positive d).le (integral_nonneg (mid_nonneg _)))
      (mul_nonneg (pow_nonneg (radius_range d).1.le d) (sq_nonneg _))) (exp_pos _).le
  refine e.trans (le_of_eq ?_)
  unfold growth
  rw [mul_add,exp_add,add_mul,exp_add]
  ring
end PlaneWave
