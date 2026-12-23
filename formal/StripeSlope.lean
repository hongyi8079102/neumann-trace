import FieldKernel
import HeatKernel
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Filter
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
variable {d : ℕ}

abbrev slope (d : ℕ) := isotropic d (4*(31/20)/(d:ℝ)^2).toNNReal

def mode (j : ℕ) (t : ℝ) := fill * stripeWeight j * cos (((j:ℝ)+1)*t)

theorem slope_mode (j : ℕ) (x : E d) :
    (∫ h, mode j (angle x h) ∂slope d) = fill * harmonic j x := by
  have m : Measurable (angle x) := (continuous_const.inner continuous_id).measurable
  have a := normal_translate
    ((((4*(31/20)/(d:ℝ)^2).toNNReal:ℝ)*‖x‖^2).toNNReal) 0 ((j:ℝ)+1)
  rw [← isotropic_projection,integral_map m.aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity),
    cos_zero,one_mul] at a
  simp only [zero_add] at a
  unfold mode slope
  rw [integral_const_mul,a,harmonic,damp,← mul_assoc]
  unfold rate Coercive.Y
  ring_nf

theorem mode_bound (j : ℕ) (t : ℝ) : ‖mode j t‖ ≤ fill * stripeWeight j := by
  have a := mul_nonneg (show 0 ≤ fill by unfold fill;norm_num) (stripe_nonneg j)
  rw [mode,Real.norm_eq_abs,abs_mul,abs_of_nonneg a]
  exact mul_le_of_le_one_right a (abs_cos_le_one _)

theorem mode_integral (x : E d) {f : E d → ℝ}
    (i : Integrable f (slope d))
    (h : ∀ z, HasSum (fun j => mode j (angle x z)) (f z - fill^2)) :
    (∫ z, f z ∂slope d) = joint x := by
  have s : Summable stripeWeight := summable_of_sum_range_le stripe_nonneg
    (fun n => (stripe_bound n).trans (sub_le_self 1 (by positivity)))
  have k := hasSum_integral_of_dominated_convergence (μ:=slope d)
    (F:=fun j z => mode j (angle x z)) (f:=fun z => f z - fill^2)
    (fun j _ => fill * stripeWeight j) (fun j => by unfold mode angle;fun_prop)
    (fun j => Eventually.of_forall fun z => mode_bound j (angle x z))
    (Eventually.of_forall fun _ => s.mul_left fill) (integrable_const _)
    (Eventually.of_forall h)
  have eq : (∫ _z : E d, fill^2 ∂slope d) = fill^2 := by simp
  simp only [slope_mode,integral_sub i (integrable_const _),eq] at k
  have e := k.unique ((harmonic_sum x).hasSum.mul_left fill)
  unfold joint stripeCorr
  linarith only [e]

end Mosaic
