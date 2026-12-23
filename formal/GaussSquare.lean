import Fourth
import HeatKernel

noncomputable section
namespace PlaneWave
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
set_option maxHeartbeats 1800000

def squareTest (b D x : ℝ) := x^4/D - (6*b)*x^2 + 9*b^2*D

theorem square_min (v : ℝ≥0) (b : ℝ) {D : ℝ} (p : 0 < D) :
    ENNReal.ofReal (6*b^2*D) ≤ ∫⁻ x, ENNReal.ofReal (squareTest b D x) ∂gaussianReal 0 v := by
  have i : Integrable (fun x : ℝ => x^4) (gaussianReal 0 v) := by
    have h : MemLp id (↑(4:ℕ)) (gaussianReal 0 v) := memLp_id_gaussianReal' _ (by simp)
    simpa [Real.norm_eq_abs,(show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs] using h.integrable_norm_pow'
  have j : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) := by
    have h : MemLp id (↑(2:ℕ)) (gaussianReal 0 v) := memLp_id_gaussianReal' _ (by simp)
    simpa [Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow'
  have m : (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = (v:ℝ) := by
    have e := variance_fun_id_gaussianReal (μ:=0) (v:=v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at e
    simpa using e
  have k : Integrable (squareTest b D) (gaussianReal 0 v) :=
    ((i.div_const D).sub (j.const_mul _)).add (integrable_const _)
  have q (x : ℝ) : 0 ≤ squareTest b D x := by
    unfold squareTest
    rw [sub_add_eq_add_sub,sub_nonneg,← sub_le_iff_le_add,le_div_iff₀ p]
    nlinarith only [sq_nonneg (x^2-3*b*D)]
  rw [← ofReal_integral_eq_lintegral_ofReal k (Filter.Eventually.of_forall q)]
  apply ENNReal.ofReal_le_ofReal
  unfold squareTest
  erw [integral_add ((i.div_const D).sub (j.const_mul (6*b))) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub (i.div_const D) (j.const_mul _), integral_div,integral_const_mul,
    normal_fourth,m,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  field_simp
  rw [le_div_iff₀ p]
  nlinarith only [sq_nonneg ((v:ℝ)-b*D)]

theorem square_direction {d : ℕ} (ξ : E d) (lam b : ℝ) {D : ℝ} (p : 0 < D) :
    ENNReal.ofReal (6*b^2*D) ≤
      ∫⁻ z, ENNReal.ofReal (squareTest b D (angle ξ z)) ∂noise d lam 1 := by
  have h := square_min (((((1:ℝ)*lam).toNNReal:ℝ)*‖ξ‖^2).toNNReal) b p
  rw [← isotropic_projection,lintegral_map (by unfold squareTest; fun_prop)
    (by unfold angle; fun_prop)] at h
  exact h
end PlaneWave
