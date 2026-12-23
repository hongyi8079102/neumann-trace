import RadialForm

noncomputable section
namespace Upper
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1600000

theorem form_lower {k : Pair → ℝ} (h : Continuous k) {f : ℝ → ℝ} (hf : MemLp f 2 μ₁)
    {r : ℝ} (bound : (∫ z, k z ^ 2 ∂μ₂) ≤ r) :
    -(√r * massSq f) ≤ form k f f := by
  let g := fun z : Pair => f z.1 * f z.2
  have i := (memLp_two_iff_integrable_sq hf.1).mp hf
  have j := hf.integrable (by norm_num)
  have a : MemLp k 2 μ₂ :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr (kernel_integrable (h.pow 2))
  have b : MemLp g 2 μ₂ := by
    apply (memLp_two_iff_integrable_sq (j.mul_prod j).aestronglyMeasurable).mpr
    simp only [mul_pow]
    exact i.mul_prod i
  have aux (x : ℝ) : ‖x‖ ^ (2:ℝ) = x^2 := by rw [rpow_two,Real.norm_eq_abs,sq_abs]
  have e : (∫ z, ‖g z‖ ^ (2:ℝ) ∂μ₂) = (massSq f)^2 := by
    simp only [aux,g,mul_pow,massSq,sq (∫ s, f s ^ 2 ∂μ₁)]
    exact integral_prod_mul (μ:=μ₁) (ν:=μ₁) (fun s => f s^2) (fun s => f s^2)
  have p : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have l := integral_mul_norm_le_Lp_mul_Lq p
    (show MemLp k (ENNReal.ofReal 2) μ₂ by simpa using a)
    (show MemLp g (ENNReal.ofReal 2) μ₂ by simpa using b)
  have m : 0 ≤ massSq f := integral_nonneg fun _ => sq_nonneg _
  rw [e,← sqrt_eq_rpow,← sqrt_eq_rpow,sqrt_sq m] at l
  simp only [aux] at l
  have t : ‖form k f f‖ ≤ √r * massSq f := by
    apply le_trans (norm_integral_le_integral_norm _)
    simp only [norm_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right (sqrt_le_sqrt bound) m)
    simpa only [g,norm_mul] using l
  rw [Real.norm_eq_abs] at t
  exact (abs_le.mp t).1
end Upper
