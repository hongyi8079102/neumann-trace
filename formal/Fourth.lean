import Projection

noncomputable section
namespace PlaneWave
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
set_option maxHeartbeats 2000000

theorem normal_fourth (v : ℝ≥0) :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  let w : ℝ := v
  let f := fun t : ℝ => exp (w*t^2/2)
  have h (t : ℝ) : HasDerivAt f (w*t*f t) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul w).div_const 2).exp using 1
    unfold f; norm_num; ring
  have j : deriv (fun t => w*t*f t) = fun t => (w+w^2*t^2)*f t := by
    ext t
    rw [(((hasDerivAt_id' t).const_mul w).fun_mul (h t)).deriv]
    ring
  have k : deriv (fun t => (w+w^2*t^2)*f t) = fun t => (3*w^2*t+w^3*t^3)*f t := by
    ext t
    rw [(((((hasDerivAt_id' t).fun_pow 2).const_mul (w^2)).const_add w).fun_mul (h t)).deriv]
    norm_num; ring
  have l := ((((hasDerivAt_id' (0:ℝ)).const_mul (3*w^2)).add
    (((hasDerivAt_id' (0:ℝ)).fun_pow 3).const_mul (w^3))).fun_mul (h 0)).deriv
  have e : (∫ x : ℝ, x^4 ∂gaussianReal 0 v) =
      iteratedDeriv 4 (mgf (fun x => x) (gaussianReal 0 v)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [e,mgf_fun_id_gaussianReal]
  simp only [zero_mul,zero_add]
  change iteratedDeriv 4 f 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,
      show deriv f = fun t => w*t*f t from funext fun t => (h t).deriv,j,k]
  simpa [Pi.add_def,f,w] using l
end PlaneWave
