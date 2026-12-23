import Domain
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace PlaneWave
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal
set_option maxHeartbeats 1800000
variable {d : ℕ}

/-- The product law, transported to Euclidean coordinates. -/
def isotropic (d : ℕ) (v : ℝ≥0) : Measure (E d) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 v)).map (WithLp.toLp 2)

instance isotropic_probability (d : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (isotropic d v) :=
  isProbabilityMeasure_map (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.aemeasurable

theorem isotropic_projection (v : ℝ≥0) (ξ : E d) :
    (isotropic d v).map (angle ξ) = gaussianReal 0 ((v:ℝ)*‖ξ‖^2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  have m : Measurable (angle ξ) := (continuous_const.inner continuous_id).measurable
  have n := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  rw [charFun_apply_real, isotropic, Measure.map_map m n,
    integral_map (m.comp n).aemeasurable (by fun_prop)]
  let f (j : Fin d) (x : ℝ) := Complex.exp (↑(t*ξ j) * (x:ℂ) * Complex.I)
  have e (x : Fin d → ℝ) :
      Complex.exp ((t:ℂ) * ↑(angle ξ (WithLp.toLp 2 x)) * Complex.I) = ∏ i, f i (x i) := by
    unfold f angle
    rw [← Complex.exp_sum]
    congr 1
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,PiLp.toLp_apply,Complex.ofReal_sum,
      Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Function.comp_apply,e]
  rw [integral_fintype_prod_eq_prod f]
  have h (i : Fin d) : (∫ x, f i x ∂gaussianReal 0 v) =
      Complex.exp (-((v:ℝ):ℂ) * (↑(t*ξ i):ℂ)^2 / 2) := by
    unfold f
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp [neg_div]
  simp_rw [h]
  rw [← Complex.exp_sum,charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  congr 1
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_sum,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_div,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end PlaneWave
