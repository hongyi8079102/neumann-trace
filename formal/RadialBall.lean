import Midpoint
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace PlaneWave
open MeasureTheory Metric Real Set
set_option maxHeartbeats 1900000
variable {d : ℕ} [NeZero d]

theorem ball_positive (d : ℕ) [NeZero d] : 0 < ballVol d :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top

theorem ball_volume {R : ℝ} (hr : 0 ≤ R) :
    volume.real (ball (0:E d) R) = R^d * ballVol d := by
  unfold ballVol Measure.real
  rw [Measure.addHaar_ball volume _ hr,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem radial_ball (d : ℕ) [NeZero d] (F : ℝ → ℝ) {R : ℝ} (hr : 0 ≤ R) :
    (∫ x in ball (0:E d) R, F ‖x‖) = d * ballVol d * ∫ t in (0:ℝ)..R, t^(d-1)*F t := by
  have h := integral_fun_norm_addHaar (volume : Measure (E d)) ((Iio R).indicator F)
  have i (x : E d) : (Iio R).indicator F ‖x‖ =
      (ball (0:E d) R).indicator (fun z => F ‖z‖) x := by simp [indicator,mem_ball]
  have j (t : ℝ) : t^(d-1)*((Iio R).indicator F t) =
      (Iio R).indicator (fun u => u^(d-1)*F u) t := by
    by_cases ht : t ∈ Iio R <;> simp [ht]
  simp only [i,finrank_euclideanSpace_fin,smul_eq_mul,nsmul_eq_mul,j] at h
  rw [integral_indicator measurableSet_ball,setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr] at h
  unfold ballVol
  rw [h,mul_assoc]

theorem ball_power (d : ℕ) [NeZero d] (k : ℕ) :
    (∫ x in ball (0:E d) 1, ‖x‖^k) = d * ballVol d / (d + (k:ℝ)) := by
  rw [radial_ball d (fun t => t^k) zero_le_one]
  simp_rw [← pow_add]
  rw [integral_pow,one_pow,zero_pow (by omega : d-1+k+1 ≠ 0),sub_zero,
    Nat.cast_add,Nat.cast_sub (show 1 ≤ d by have := NeZero.ne d; omega),Nat.cast_one]
  ring_nf

theorem second_shell (d : ℕ) [NeZero d] :
    (∫ x in ball (0:E d) 1, (level x)^2) ≤ 2*ballVol d := by
  let B := ball (0:E d) 1
  have k (j : ℕ) : IntegrableOn (fun x : E d => ‖x‖^j) B :=
    ((show Continuous (fun x : E d => ‖x‖^j) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have i : IntegrableOn (fun _ : E d => (1:ℝ)) B := integrableOn_const measure_ball_ne_top
  have e (x : E d) : (level x)^2 = (d:ℝ)^2/4 * (1-2*‖x‖^2+‖x‖^4) := by unfold level; ring
  simp_rw [e]
  rw [integral_const_mul]
  erw [integral_add (i.sub ((k 2).const_mul 2)) (k 4)]
  simp only [Pi.sub_apply]
  rw [integral_sub i ((k 2).const_mul 2),integral_const_mul,ball_power,ball_power,
    setIntegral_const,smul_eq_mul,mul_one]
  change (d:ℝ)^2/4 * (ballVol d - 2 * _ + _) ≤ _
  have h := dim_pos d
  have v := ball_positive d
  norm_num
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos h v]

theorem mass_integral (d : ℕ) [NeZero d] :
    unitMass d = d * ballVol d * ∫ t in (0:ℝ)..1,
      t^(d-1)*((offset d + d/2*(1-t^2))*profile d (d/2*(1-t^2))) := by
  let F := fun t : ℝ => (offset d + d/2*(1-t^2))*profile d (d/2*(1-t^2))
  have e (x : E d) : (offset d+level x)*unitWeight x =
      (ball (0:E d) 1).indicator (fun z => F ‖z‖) x := by
    unfold unitWeight window
    simp only [level_pos]
    by_cases h : ‖x‖ < 1 <;> simp [F,indicator,mem_ball,h,level]
  unfold unitMass
  simp_rw [e]
  rw [integral_indicator measurableSet_ball,radial_ball d F zero_le_one]
end PlaneWave
