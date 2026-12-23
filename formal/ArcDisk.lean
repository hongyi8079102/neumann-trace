import CapSection

/- Differentiate the integrated transverse disk, including its moving edge. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3500000
variable {m : ℕ} [NeZero m]

def arcA (d h t : ℝ) := d/2*(1-h^2-(cos t-h)^2)
def arcB (d h t : ℝ) := d*h*(cos t-h)
def disk (m : ℕ) (d h : ℝ) (j : ℕ) (t : ℝ) :=
  sin t ^ m * sectionPoly m (arcA d h t) (arcB d h t) j

theorem arc_gap (d h t : ℝ) :
    2*arcA d h t - 2*arcB d h t = d*sin t^2 := by
  unfold arcA arcB
  linear_combination -d * Real.sin_sq_add_cos_sq t

theorem disk_identity (d h t : ℝ) (j : ℕ) :
    (m+2*(j:ℝ))*disk m d h j t =
      sin t^m * arcB d h t^j + 2*j*arcA d h t*disk m d h (j-1) t := by
  have hm := dim_pos m
  cases j with
  | zero => simp [disk,sectionPoly]; field_simp
  | succ j =>
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,disk,sectionPoly]
    field_simp
    ring

theorem disk_deriv (d h t : ℝ) (j : ℕ) :
    HasDerivAt (disk m d h j) (cos t*sin t^(m-1)*arcB d h t^j +
      j*d*(cos t-h)*sin t*disk m d h (j-1) t) t := by
  have hm := dim_pos m
  have em : sin t ^ m = sin t^(m-1)*sin t := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))]
  have sm := (Real.hasDerivAt_sin t).fun_pow m
  induction j with
  | zero =>
    simp only [disk,sectionPoly,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one]
    convert sm.mul_const (1/(m:ℝ)) using 1
    field_simp
    ring
  | succ j ih =>
    have ha : HasDerivAt (arcA d h) (d*(cos t-h)*sin t) t := by
      convert (((((Real.hasDerivAt_cos t).sub_const h).fun_pow 2).const_sub
        (1-h^2)).const_mul (d/2)) using 1
      norm_num
      ring
    have hb := ((Real.hasDerivAt_cos t).sub_const h).const_mul (d*h)
    have hk := (sm.fun_mul (hb.fun_pow (j+1))).add
      ((ha.const_mul (2*(j+1:ℝ))).fun_mul ih)
    have e : disk m d h (j+1) = fun x =>
        (sin x^m * arcB d h x^(j+1) + 2*(j+1:ℝ)*arcA d h x*disk m d h j x) /
          (m+2*(j+1:ℝ)) := by
      funext x
      rw [eq_div_iff (by positivity),mul_comm]
      simpa using disk_identity (m:=m) d h x (j+1)
    rw [e,Nat.add_sub_cancel]
    convert hk.div_const (m+2*(j+1:ℝ)) using 1
    push_cast
    rw [eq_div_iff (by positivity)]
    have q := disk_identity (m:=m) d h t j
    rw [em] at q ⊢
    change _ = _ + _
    simp only [← show arcB d h t = d*h*(cos t-h) from rfl, pow_succ _ j]
    linear_combination
      (j+1:ℝ)*d*(cos t-h)*sin t * q -
      (j+1:ℝ)*cos t*sin t^(m-1)*arcB d h t^j * arc_gap d h t

theorem disk_continuous (d h : ℝ) (j : ℕ) : Continuous (disk m d h j) :=
  continuous_iff_continuousAt.mpr fun t => (disk_deriv d h t j).continuousAt
end PlaneWave
