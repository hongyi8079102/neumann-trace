import OpenSet

/- Use the unit ball. In the paper's coordinates the midpoint is √d times x. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real Metric Filter
open scoped RealInnerProductSpace NNReal
set_option maxHeartbeats 1900000
variable {d : ℕ}

def level (x : E d) := (d:ℝ)/2*(1-‖x‖^2)
def window (d : ℕ) (t : ℝ) := if 0 < t then profile d t else 0
def unitWeight (x : E d) := window d (level x)
def unitMass (d : ℕ) := ∫ x : E d, (offset d + level x)*unitWeight x
def midY (h : E d) := (d:ℝ)*‖h‖^2
def midDepth (h x : E d) := level x - midY h / 2
def midKernel (h x : E d) :=
  (offset d + midY h + midDepth h x)^2 * unitWeight (x+h) * unitWeight (x-h)
def midIntegral (h : E d) := ∫ x, midKernel h x
def halfShift (ξ : E d) := (2*radius d)⁻¹ • ξ
def jac (d : ℕ) := 2*(radius d)^2/d

theorem dim_pos (d : ℕ) [NeZero d] : 0 < (d:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)

theorem level_pos [NeZero d] (x : E d) : 0 < level x ↔ ‖x‖ < 1 := by
  have a := dim_pos d
  unfold level
  rw [mul_pos_iff_of_pos_left (by positivity),sub_pos]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

theorem unit_weight_raw [NeZero d] (x : E d) :
    raw (radius d • x) = unitWeight x := by
  have r := (radius_range d).1
  have h : depth (radius d • x) = level x := by
    unfold depth level
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r]
    field_simp
    ring
  have e : radius d • x ∈ ball (0:E d) (radius d) ↔ 0 < level x := by
    rw [level_pos,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos r]
    exact ⟨fun h => lt_of_mul_lt_mul_left (h.trans_eq (mul_one _).symm) r.le, mul_lt_of_lt_one_right r⟩
  simp only [raw,Set.indicator,unitWeight,window,h,e]

theorem radius_sq (d : ℕ) [NeZero d] :
    (radius d)^2 * (1+2*offset d/d) = 1 := by
  have s : 0 < offset d := by unfold offset; split_ifs <;> positivity
  have h : 0 < 1+2*offset d/d := by positivity
  unfold radius
  rw [inv_pow,sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem deficit_unit [NeZero d] (x : E d) :
    1 - ‖radius d • x‖^2 = jac d * (offset d + level x) := by
  have r := (radius_range d).1
  have a := dim_pos d
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos r]
  unfold jac level
  have h := radius_sq d
  field_simp at h ⊢
  linarith only [h]

theorem midpoint_factor [NeZero d] (h x : E d) :
    1-⟪radius d • (x+h),radius d • (x-h)⟫ =
      jac d * (offset d + midY h + midDepth h x) := by
  have e := deficit_unit x
  have a := dim_pos d
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radius_range d).1] at e
  rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm x h]
  unfold midDepth midY jac
  unfold jac at e
  field_simp at e ⊢
  linarith only [e]

theorem shift_scale (ξ : E d) :
    (2*radius d) • halfShift ξ = ξ := by
  have := (radius_range d).1
  exact smul_inv_smul₀ (by positivity) ξ

theorem shift_y (ξ : E d) :
    midY (halfShift ξ) = radial (frequencyScale d) ξ := by
  unfold midY halfShift radial frequencyScale
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by have := (radius_range d).1; positivity)]
  ring

theorem shift_inside [NeZero d] (ξ : E d) (h : ‖ξ‖ < 2*radius d) :
    midY (halfShift ξ) < d := by
  have r := (radius_range d).1
  have e : ‖halfShift ξ‖ < 1 := by
    unfold halfShift
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀ (by positivity),mul_one]
    exact h
  exact mul_lt_of_lt_one_right (dim_pos d) (by nlinarith [norm_nonneg (halfShift ξ)])

theorem levels (h x : E d) :
    level (x+h) = midDepth h x - d*⟪h,x⟫ ∧ level (x-h) = midDepth h x + d*⟪h,x⟫ := by
  unfold midDepth midY level
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_comm h x]
  constructor <;> ring
end PlaneWave
