import ArcIndicator
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter AddCircle
open scoped ComplexConjugate ComplexInnerProductSpace
set_option maxHeartbeats 2200000

def shift (t : ℝ) : Phase := ↑(t/(2*π))
def translated (r : ℝ) (x : Phase) := pulse (x + shift r)

theorem phase_add (n : ℤ) (x y : Phase) :
    fourier n (x+y) = fourier n x * fourier n y := by
  rw [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  rfl

theorem shift_char (n : ℤ) (r s : ℝ) :
    (conj (fourier n (shift r)) * fourier n (shift s)).re =
      Real.cos ((n:ℝ)*(s-r)) := by
  have h : conj (fourier n (shift r)) = fourier n (-shift r) := by
    rw [← fourier_neg,fourier_apply,fourier_apply,neg_smul,smul_neg]
  rw [h,← phase_add,neg_add_eq_sub,shift,shift,← AddCircle.coe_sub,fourier_coe_apply]
  have v : 2 * (π:ℂ) * Complex.I * n * ↑(s/(2*π)-r/(2*π)) / ↑(1:ℝ) =
      ↑((n:ℝ)*(s-r)) * Complex.I := by
    push_cast
    field_simp
    ring
  rw [v,Complex.exp_ofReal_mul_I_re]

theorem shift_coeff (n : ℤ) (r : ℝ) :
    fourierCoeff (translated r) n = fourier n (shift r) * coeff n := by
  rw [coeff,fourierCoeff,fourierCoeff,← integral_const_mul]
  let f (x : Phase) := fourier n (shift r) * (fourier (-n) x • pulse x)
  change _ = ∫ x, f x ∂uniform
  rw [← integral_add_right_eq_self f (shift r)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have a : fourier n (shift r) * fourier (-n) (shift r) = 1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  simp only [translated,f,phase_add,smul_eq_mul]
  conv_lhs => rw [← one_mul (fourier (-n) x),← a]
  ring

theorem translated_mem (r : ℝ) : MemLp (translated r) 2 uniform := by
  have m : Measurable gate := measurable_const.indicator arc_meas
  refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1
    (Eventually.of_forall fun x => ?_)
  · exact (Complex.continuous_ofReal.measurable.comp m).comp (measurable_id.add_const _)
  · by_cases a : x + shift r ∈ arc <;> simp [translated,pulse,gate,a]

def sample (r : ℝ) := (translated_mem r).toLp _

theorem sample_repr (r : ℝ) (n : ℤ) :
    ⟪fourierBasis n, sample r⟫ = fourier n (shift r) * coeff n := by
  rw [← fourierBasis.repr_apply_apply, fourierBasis_repr,← shift_coeff,
    fourierCoeff,fourierCoeff]
  apply integral_congr_ae
  filter_upwards [(translated_mem r).coeFn_toLp] with x hx
  rw [show sample r x = translated r x from hx]

theorem sample_inner (r s : ℝ) :
    ⟪sample r, sample s⟫ =
      ↑(∫ x, gate (x+shift r) * gate (x+shift s) ∂uniform) := by
  rw [L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(translated_mem r).coeFn_toLp,(translated_mem s).coeFn_toLp] with x a b
  rw [show sample r x = translated r x from a,show sample s x = translated s x from b]
  simp [translated,pulse,mul_comm]

theorem phase_series (r s : ℝ) :
    HasSum (fun j => mode j (s-r))
      ((∫ x, gate (x+shift r) * gate (x+shift s) ∂uniform) - fill^2) := by
  apply mode_series coeff_zero coeff_neg coeff_nonzero
  have a := (fourierBasis.hasSum_inner_mul_inner (sample r) (sample s)).mapL Complex.reCLM
  rw [sample_inner] at a
  simp only [Complex.reCLM_apply,Complex.ofReal_re] at a
  have h (n : ℤ) : ⟪sample r,fourierBasis n⟫ = conj (fourier n (shift r) * coeff n) := by
    rw [← sample_repr,inner_conj_symm]
  simp_rw [h,sample_repr,shifted_real,shift_char] at a
  exact a

end Mosaic
