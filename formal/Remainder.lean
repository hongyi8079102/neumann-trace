import PositiveGaussian
import HalfGaussian

noncomputable section
namespace Upper
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 2400000

def triangle (y : ℝ) (z : Pair) :=
  halfSq y (z.1-z.2) * (1/floorS z.2^2)

theorem triangle_cont (y : ℝ) : Continuous (triangle y) := by
  unfold triangle halfSq floorS
  fun_prop (disch := intros; exact pow_ne_zero _ (floor_pos _).ne')

theorem tri_bound {y : ℝ} (hy : 0 < y) :
    (∫ z, triangle y z ∂μ₂) ≤ 2*y*(√π*√y)*(2/(3/20)) := by
  have i := kernel_integrable (triangle_cont y)
  have h : Continuous (fun t => 1/floorS t^2) := by
    unfold floorS; fun_prop (disch := intros; exact pow_ne_zero _ (floor_pos _).ne')
  rw [integral_prod_symm _ i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left floor_integral (by positivity))
  rw [← integral_const_mul]
  apply integral_mono i.integral_prod_right
    ((h.continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
  intro t
  simp only [triangle,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (half_shift hy t) (by positivity)

theorem tri_point {y : ℝ} (hy : 0 < y) {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) :
    (remK y (s,t))^2 ≤ exp (-y)/(128*π*y)*triangle y (s,t) := by
  have p := hs_point ht (sub_nonneg.mpr hst) (by norm_num : (0:ℝ)<3/20)
  dsimp only at p
  rw [show t+(s-t)=s by ring] at p
  change (floorS s-floorS t)^4/(floorS s^2*floorS t^2) ≤ _ at p
  have ge : (G y (s,t))^2 = exp (-y)*exp (-(1/(4*y))*(s-t)^2)/(8*π*y) := by
    simp only [G,div_pow,sq_sqrt (show 0 ≤ 8*π*y by positivity),← exp_nat_mul,← exp_add]
    congr 2
    ring
  rw [remK,mul_pow,ge]
  simp only [triangle,halfSq,max_eq_right (sub_nonneg.mpr hst)]
  have r := mul_le_mul_of_nonneg_left p
    (show 0 ≤ exp (-y)*exp (-(1/(4*y))*(s-t)^2)/(128*π*y) by positivity)
  unfold floorS at *
  ring_nf at r ⊢
  exact r

theorem rem_sym (y s t : ℝ) : remK y (s,t) = remK y (t,s) := by
  simp only [remK,G,sub_sq_comm t s,sub_sq_comm (floorS t) (floorS s)]
  ring

theorem tri_sum {y : ℝ} (hy : 0 < y) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    remK y (s,t)^2 ≤ exp (-y)/(128*π*y)*(triangle y (s,t) + triangle y (t,s)) := by
  have nn (z : Pair) : 0 ≤ triangle y z := by unfold triangle halfSq; positivity
  have ha : 0 ≤ exp (-y)/(128*π*y) := by positivity
  rcases le_total t s with p|p
  · exact (tri_point hy ht p).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (nn (t,s))) ha)
  · rw [rem_sym]
    exact (tri_point hy hs p).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (nn (s,t))) ha)

theorem hs_num {y : ℝ} (hy : 0 < y) :
    exp (-y)/(128*π*y) * (2*y*(√π*√y)*(2/(3/20)) + 2*y*(√π*√y)*(2/(3/20))) =
      √y*exp (-y)/(16*√π*(3/20)) := by
  have p := pi_pos
  field_simp
  ring_nf
  rw [sq_sqrt pi_pos.le]; ring

theorem rem_hs {y : ℝ} (hy : 0 < y) :
    (∫ z, remK y z ^ 2 ∂μ₂) ≤ √y*exp (-y)/(16*√π*(3/20)) := by
  let a := exp (-y)/(128*π*y)
  have ha : 0 ≤ a := by unfold a; positivity
  have i := kernel_integrable (triangle_cont y)
  have j : Integrable (fun z => triangle y z.swap) μ₂ :=
    kernel_integrable ((triangle_cont y).comp continuous_swap)
  have k : Integrable (fun z => remK y z ^ 2) μ₂ :=
    kernel_integrable ((rem_cont y).pow 2)
  have n : Integrable (fun z => a*(triangle y z + triangle y z.swap)) μ₂ :=
    (i.add j).const_mul a
  have h := integral_mono_ae k n
    (window_ae.mono (fun z hz => tri_sum hy z.1 z.2 hz.1.1 hz.2.1))
  rw [integral_const_mul,integral_add i j,integral_prod_swap (μ:=μ₁) (ν:=μ₁) (triangle y)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (tri_bound hy) (tri_bound hy)) ha).trans_eq
    (hs_num hy))
end Upper
