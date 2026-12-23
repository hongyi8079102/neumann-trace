import SphereCone
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter
set_option maxHeartbeats 1700000
variable {m : ℕ} [NeZero m] {F : ℝ → ℝ}

def upperDisk (m : ℕ) (F : ℝ → ℝ) (z : ℝ × ℝ) :=
  if 0 < z.2 then z.2^(m-1) * sectionValue F z.1 (z.1^2+z.2^2) else 0

omit [NeZero m] in
theorem disk_int (m : ℕ) (c : Continuous F) (b : ∀ u, ‖F u‖ ≤ 1) :
    Integrable (upperDisk m F) := by
  let D := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have i : IntegrableOn (fun z : ℝ × ℝ => z.2^(m-1)) D :=
    (continuous_snd.pow _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi := (integrable_indicator_iff (show MeasurableSet D from measurableSet_Icc.prod measurableSet_Icc)).mpr i
  refine hi.mono ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold upperDisk sectionValue
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    refine Measurable.mul (by fun_prop) ?_
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  filter_upwards with z
  unfold upperDisk sectionValue
  split_ifs with h k
  · have hz : z ∈ D := by
      exact ⟨⟨by nlinarith [sq_nonneg z.2],by nlinarith [sq_nonneg z.2]⟩,
        ⟨by linarith,by nlinarith [sq_nonneg z.1]⟩⟩
    rw [indicator_of_mem hz,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (b _)
  · simp
  · simp

omit [NeZero m] in
theorem disk_slice (m : ℕ) (c : Continuous F) (b : ∀ u, ‖F u‖ ≤ 1) :
    axialIntegral m (sectionValue F) = m * ballVol m * ∫ z, upperDisk m F z := by
  have i : Integrable (upperDisk m F) (volume.prod volume) := disk_int m c b
  unfold axialIntegral
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,integral_prod _ i,integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← integral_indicator measurableSet_Ioi]
  rfl

theorem disk_polar {z : ℝ × ℝ} (hz : z ∈ polarCoord.target) :
    z.1 • upperDisk m F (polarCoord.symm z) =
      (Iio (1:ℝ)).indicator (fun r => r^m) z.1 *
      (Ioi (0:ℝ)).indicator (fun t => sin t ^ (m-1)*F (cos t)) z.2 := by
  rw [polarCoord_target] at hz
  obtain ⟨r,t⟩ := z
  have hr : 0 < r := hz.1
  have ht : -π < t ∧ t < π := hz.2
  have e : (r*cos t)^2+(r*sin t)^2 = r^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have h : r^2 < 1 ↔ r < 1 := by constructor <;> intro <;> nlinarith
  simp only [polarCoord_symm_apply,upperDisk,sectionValue,smul_eq_mul,indicator,mem_Iio,
    mem_Ioi,e,h,sqrt_sq hr.le,mul_div_cancel_left₀ _ hr.ne']
  by_cases u : 0 < t
  · rw [if_pos (mul_pos hr (sin_pos_of_pos_of_lt_pi u ht.2)),if_pos u]
    by_cases j : r < 1
    · rw [if_pos j,if_pos j,mul_pow]
      have a : r * r^(m-1) = r^m := by
        rw [← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))]
      linear_combination sin t^(m-1)*F (cos t)*a
    · simp [j]
  · have a := mul_nonpos_of_nonneg_of_nonpos hr.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt u) ht.1.le)
    simp [u,not_lt.mpr a]

theorem sphere_polar (c : Continuous F) (b : ∀ u, ‖F u‖ ≤ 1) :
    (∫ u, F ((u:E (m+1)) 0) ∂surface (m+1)) =
      m * ballVol m * ∫ t in Ioo (0:ℝ) π, sin t^(m-1)*F (cos t) := by
  have p := sphere_slice (m:=m) c b
  rw [disk_slice m c b,← integral_comp_polarCoord_symm] at p
  have e := setIntegral_congr_fun (μ:=volume) polarCoord.open_target.measurableSet
    (fun z hz => disk_polar (m:=m) (F:=F) (z:=z) hz)
  rw [e,polarCoord_target] at p
  have a : (∫ r in Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun t => t^m) r) = 1/((m:ℝ)+1) := by
    rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
    simp
  have h : Ioo (-π) π ∩ Ioi (0:ℝ) = Ioo 0 π := by
    ext x
    simp only [mem_inter_iff,mem_Ioo,mem_Ioi]
    constructor
    · rintro ⟨⟨_,k⟩,q⟩;exact ⟨q,k⟩
    · rintro ⟨q,k⟩; exact ⟨⟨by linarith [pi_pos],k⟩,q⟩
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod_mul _ _ _ _,a,setIntegral_indicator measurableSet_Ioi,h] at p
  apply mul_right_cancel₀ (show (1:ℝ)/((m:ℝ)+1) ≠ 0 by positivity)
  rw [p]
  ring

end PlaneWave
