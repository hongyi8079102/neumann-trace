import PolarLens

/- Integrate each transverse disk exactly. The recurrence has no subtraction
of successive moments and also applies to sections of radius zero. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 2200000
variable {m : ℕ} [NeZero m]

def sectionPoly (m : ℕ) (A B : ℝ) : ℕ → ℝ
  | 0 => 1 / m
  | j+1 => (B^(j+1) + 2*(j+1:ℝ)*A*sectionPoly m A B j) / (m+2*(j+1:ℝ))

theorem section_moment (A C R : ℝ) (j : ℕ) :
    (∫ t in (0:ℝ)..R, t^(m-1)*(A-C*t^2)^j) =
      R^m * sectionPoly m A (A-C*R^2) j := by
  have hm := NeZero.ne m
  have hm' := dim_pos m
  induction j with
  | zero =>
    simp only [pow_zero,mul_one,integral_pow, Nat.sub_add_cancel (show 1 ≤ m by omega),
      zero_pow hm,sub_zero,sectionPoly]
    rw [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
    ring
  | succ j ih =>
    let F := fun t : ℝ => t^m * (A-C*t^2)^(j+1)
    let P := fun (k : ℕ) (t : ℝ) => t^(m-1)*(A-C*t^2)^k
    have i (k : ℕ) : IntervalIntegrable (P k) volume 0 R :=
      (show Continuous (P k) by unfold P; fun_prop).intervalIntegrable _ _
    have e (t : ℝ) : HasDerivAt F
        ((m+2*(j+1:ℝ))*P (j+1) t - (2*(j+1:ℝ)*A)*P j t) t := by
      have h := hasDerivAt_id' t
      have k := (((h.fun_pow 2).const_mul C).const_sub A).fun_pow (j+1)
      convert (h.fun_pow m).fun_mul k using 1
      unfold P
      rw [show t^m = t^(m-1)*t by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      push_cast
      simp only [pow_succ _ j]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=R)
      (fun t _ => e t) (((i (j+1)).const_mul _).sub ((i j).const_mul _))
    rw [intervalIntegral.integral_sub ((i (j+1)).const_mul _) ((i j).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    simp only [P,F,zero_pow hm,zero_mul,sub_zero,ih] at h
    rw [sectionPoly,← mul_div_assoc,eq_div_iff (by positivity)]
    linarith only [h]

def capSection (m : ℕ) (A B C : ℝ) (j : ℕ) :=
  (√((A-B)/C))^m * sectionPoly m A B j

theorem cap_section {A B C : ℝ} (hc : 0 < C) (j : ℕ) :
    (∫ t in Ioi (0:ℝ), t^(m-1)*(if B < A-C*t^2 then (A-C*t^2)^j else 0)) =
      capSection m A B C j := by
  let R := √((A-B)/C)
  have hr : 0 ≤ R := sqrt_nonneg _
  let f := fun t : ℝ => t^(m-1)*(A-C*t^2)^j
  refine Eq.trans (b := ∫ t in Ioi (0:ℝ), (Iio R).indicator f t) ?_ ?_
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h : t ∈ Iio R ↔ B < A-C*t^2 := by
      rw [mem_Iio,show R = √((A-B)/C) from rfl,Real.lt_sqrt (le_of_lt (mem_Ioi.mp ht)),lt_div_iff₀ hc]
      constructor <;> intro h <;> linarith
    by_cases e : B < A-C*t^2 <;> simp [f,indicator,h,e]
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr]
  unfold f capSection
  rw [section_moment]
  by_cases h : 0 ≤ (A-B)/C
  · have q : A-C*R^2 = B := by
      dsimp [R]
      rw [Real.sq_sqrt h]
      field_simp
    rw [q]
  · simp [R,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h),zero_pow (NeZero.ne m)]

theorem cap_one_dimensional (m : ℕ) [NeZero m] {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    capMoment (m+1) y j =
      (∫ a : ℝ, (m:ℝ) * ballVol m * capSection m (axialDepth (m+1) y (a^2))
        |axialTilt (m+1) y a| (((m+1:ℕ):ℝ)/2) j) / ballVol (m+1) := by
  rw [polar_cap m hy,axialIntegral]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  dsimp only
  rw [← cap_section (m:=m) (C:=((m+1:ℕ):ℝ)/2) (by positivity)]
  have k (t : ℝ) : axialDepth (m+1) y (a^2+t^2) =
      axialDepth (m+1) y (a^2) - ((m+1:ℕ):ℝ)/2*t^2 := by unfold axialDepth; ring
  simp only [axialPower,k]
end PlaneWave
