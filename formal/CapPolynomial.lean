import SineCaps

/- A single positive series for both parities, including the closed endpoints.
Here n = d - 2 and m = n + 1. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 2400000

def capResidual (n i : ℕ) (h : ℝ) :=
  ∫ t in (0:ℝ)..arccos h, sin t ^ n * (1-cos t)^i

def capFactor (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => capFactor n i * (n+1+i:ℝ) / (n+1+2*i:ℝ)

def capPoly (n N : ℕ) (h : ℝ) :=
  ∑ i ∈ Finset.range N, capFactor n i / (n+1+2*i:ℝ) * (1-h)^i

theorem cap_primitive (n i : ℕ) (t : ℝ) :
    HasDerivAt (fun x => sin x^(n+1) * (1-cos x)^i)
      ((n+1+2*i:ℝ)*(sin t^n*(1-cos t)^i) -
        (n+1+i:ℝ)*(sin t^n*(1-cos t)^(i+1))) t := by
  have h := ((Real.hasDerivAt_sin t).fun_pow (n+1)).fun_mul
    (((Real.hasDerivAt_cos t).const_sub 1).fun_pow i)
  convert h using 1
  cases i with
  | zero =>
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
      pow_zero]
    ring
  | succ i =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    linear_combination -(i+1:ℝ)*sin t^n*(1-cos t)^i * sin_sq_add_cos_sq t

theorem cap_residual_step (n i : ℕ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) :
    (n+1+2*i:ℝ)*capResidual n i h - (n+1+i:ℝ)*capResidual n (i+1) h =
      (√(1-h^2))^(n+1)*(1-h)^i := by
  have I (k : ℕ) := ((continuous_sin.pow n).mul
    (((continuous_const (y:=(1:ℝ))).sub continuous_cos).pow k)).intervalIntegrable 0 (arccos h) (μ:=volume)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=arccos h)
      (fun t _ => cap_primitive n i t) (((I i).const_mul _).sub ((I (i+1)).const_mul _))
  rw [intervalIntegral.integral_sub ((I i).const_mul _) ((I (i+1)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    cos_arccos (by linarith) hi,sin_arccos,sin_zero,zero_pow (by omega),zero_mul,sub_zero] at e
  exact e

theorem cap_expansion (n N : ℕ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) :
    sineCap h n = (√(1-h^2))^(n+1)*capPoly n N h + capFactor n N*capResidual n N h := by
  induction N with
  | zero => simp [capPoly,capFactor,capResidual,sine_cap_integral lo hi]
  | succ i ih =>
    rw [ih,capFactor]
    unfold capPoly
    rw [Finset.sum_range_succ]
    have a := cap_residual_step n i lo hi
    field_simp
    linear_combination capFactor n i * a

theorem cap_remainder_bounds (n N : ℕ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) :
    0 ≤ capResidual n N h ∧ capResidual n N h ≤ sineCap h n := by
  have H (t : ℝ) (ht : t ∈ Set.Icc 0 (arccos h)) : 0 ≤ sin t ∧ 0 ≤ 1-cos t ∧ 1-cos t ≤ 1 := by
    have c := cos_le_cos_of_nonneg_of_le_pi ht.1 (arccos_le_pi _) ht.2
    rw [cos_arccos (by linarith) hi] at c
    exact ⟨sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (arccos_le_pi _)),
      sub_nonneg.mpr (cos_le_one _),by linarith⟩
  unfold capResidual
  constructor
  · apply intervalIntegral.integral_nonneg (arccos_nonneg _)
    intro t ht
    obtain ⟨a,b,_⟩ := H t ht
    positivity
  · rw [← sine_cap_integral lo hi]
    refine intervalIntegral.integral_mono_on (arccos_nonneg _) ?_ ?_ ?_
    · exact (show Continuous (fun t : ℝ => sin t^n*(1-cos t)^N) by fun_prop).intervalIntegrable _ _
    · exact (continuous_sin.pow n).intervalIntegrable _ _
    intro t ht
    obtain ⟨a,b,c⟩ := H t ht
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ b c)

theorem cap_factor_nonneg (n k : ℕ) : 0 ≤ capFactor n k := by
  induction k with
  | zero => simp [capFactor]
  | succ i ih => rw [capFactor]; positivity

theorem cap_poly_le (n N : ℕ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) :
    capPoly n N h ≤ capPoly n N 0 := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith) i) (div_nonneg (cap_factor_nonneg n i) (by positivity))

theorem cap_polynomial_bound (n N : ℕ) {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1)
    (small : capFactor n N < 1) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ capPoly n N 0 * capFactor n N / (1-capFactor n N) ∧
      sineCap h n = (√(1-h^2))^(n+1)*(capPoly n N h + e) := by
  have H := cap_expansion n N lo hi
  obtain ⟨a,b⟩ := cap_remainder_bounds n N lo hi
  have t := cap_factor_nonneg n N
  have g : 0 < 1-capFactor n N := by linarith
  let W := (√(1-h^2))^(n+1)
  have hw : 0 ≤ W := by unfold W; positivity
  have L := cap_poly_le n N lo hi
  have I := mul_le_mul_of_nonneg_left L hw
  have K : capResidual n N h * (1-capFactor n N) ≤ W*capPoly n N 0 := by
    change sineCap h n = W * _ + _ at H
    linarith only [H,I,b]
  have J := mul_le_mul_of_nonneg_left K t
  rcases eq_or_lt_of_le hw with he|he
  · refine ⟨0,le_rfl,?_,?_⟩
    · apply div_nonneg _ g.le
      refine mul_nonneg ?_ t
      unfold capPoly
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (div_nonneg (cap_factor_nonneg n i) (by positivity)) (by simp)
    · have z : capResidual n N h = 0 := by
        rw [← he,zero_mul] at K
        exact le_antisymm (nonpos_of_mul_nonpos_left K g) a
      rw [H,z,mul_zero,add_zero,add_zero]
  · refine ⟨capFactor n N * capResidual n N h/W,by positivity,?_,?_⟩
    · rw [div_le_div_iff₀ he g]
      linarith only [J]
    · change _ = W*_
      rw [mul_add,mul_div_cancel₀ _ he.ne']
      exact H
end PlaneWave
