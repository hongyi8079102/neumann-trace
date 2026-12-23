import ArcFlux
import ArcChange
import SineCaps

/- Recover the common angular normalization from the unshifted ball. -/
noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 3000000
variable {m : ℕ} [NeZero m] {d h : ℝ}

theorem cap_volume (hd : d = ((m+1:ℕ):ℝ)) (lo : 0 ≤ h) (hi : h ≤ 1) (j : ℕ) :
    d * ballVol (m+1) * capMoment (m+1) (d*h^2) j =
      2 * m * ballVol m * rawI m d h j := by
  have dp : 0 < d := hd.symm ▸ dim_pos (m+1)
  have hp : 0 ≤ d*h^2 := by positivity
  have b := (ball_positive (m+1)).ne'
  have e (a : ℝ) :
      capSection m (axialDepth (m+1) (d*h^2) (a^2)) |axialTilt (m+1) (d*h^2) a|
        (((m+1:ℕ):ℝ)/2) j = arcLine m d h j a := by
    unfold arcLine axialDepth axialTilt
    rw [← hd,mul_div_cancel_left₀ _ dp.ne',sqrt_sq lo]
  rw [cap_one_dimensional m hp]
  simp_rw [e, integral_const_mul,arc_change dp lo hi (m:=m)]
  have k : rawI m d h j = d * ∫ t in (0:ℝ)..arccos h, sin t * disk m d h j t := by
    simp only [rawI,arcSlice,mul_assoc,intervalIntegral.integral_const_mul]
  rw [k]
  field_simp
  ring

theorem full_cap_volume (m : ℕ) [NeZero m] :
    ((m+1:ℕ):ℝ) * ballVol (m+1) = 2 * m * ballVol m * sineCap 0 (m-1) := by
  let d := ((m+1:ℕ):ℝ)
  have dp : 0 < d := dim_pos (m+1)
  have e := arc_balance (m:=m) (d:=d) (by simp [d]) (h:=0) le_rfl zero_le_one 0
  rw [arc_edge_first d le_rfl zero_le_one,arc_edge_zero m d le_rfl zero_le_one] at e
  have k : rawI m d 0 0 = sineCap 0 (m-1) := by
    apply mul_left_cancel₀ dp.ne'
    simpa using e
  have p := cap_volume (m:=m) (d:=d) rfl (h:=0) le_rfl zero_le_one 0
  rw [k,zero_pow (by decide : 2 ≠ 0),mul_zero,cap_at_zero,unitMoment,mul_one] at p
  exact p

theorem full_cap_positive (m : ℕ) [NeZero m] : 0 < sineCap 0 (m-1) := by
  have p := mul_pos (dim_pos (m+1)) (ball_positive (m+1))
  rw [full_cap_volume m] at p
  exact pos_of_mul_pos_right p (by have := ball_positive m; positivity)

theorem cap_as_arc (hd : d = ((m+1:ℕ):ℝ)) (lo : 0 ≤ h) (hi : h ≤ 1) (j : ℕ) :
    capMoment (m+1) (d*h^2) j = rawI m d h j / sineCap 0 (m-1) := by
  have e := cap_volume hd lo hi j
  have v := full_cap_volume m
  rw [← hd] at v
  rw [v,mul_assoc (2*m*ballVol m),mul_comm (sineCap 0 (m-1))] at e
  rw [eq_div_iff (full_cap_positive m).ne']
  exact mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (dim_pos m)) (ball_positive m)).ne' e
end PlaneWave
