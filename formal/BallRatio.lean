import WallisBound

noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 2500000

def capRatio (d : ℕ) := 2*ballVol (d-1) / (√(d:ℝ)*ballVol d)

theorem ball_recursion {d : ℕ} (hd : 2 ≤ d) :
    ballVol d = 2*ballVol (d-1)*sineCap 0 d := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  have e := full_cap_volume (n+1)
  rw [Nat.add_sub_cancel] at e
  rw [wallis_step, show n+2-1=n+1 by omega, ← mul_div_assoc,eq_div_iff (by positivity)]
  rw [show n+1+1=n+2 by omega] at e
  push_cast at e
  linarith only [e]

theorem cap_ratio_bound {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    capRatio d ≤ √(2/π)*wallisFactor d := by
  have dp := dim_pos d
  haveI : NeZero (d-1) := ⟨by omega⟩
  have vp := ball_positive (d-1)
  have jp := full_cap_positive (d+1)
  rw [Nat.add_sub_cancel] at jp
  have gp : 0 < wallisFactor d := by unfold wallisFactor; positivity
  have h := wallis_lower (show 0 < d by omega)
  unfold wallisLower at h
  have t : 1 ≤ √(2/π)*wallisFactor d * (√(d:ℝ)*sineCap 0 d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt dp.le]
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/π by positivity)
    rw [show 2/π*(π/2) = 1 by have := pi_pos; field_simp] at m
    linarith only [m]
  unfold capRatio
  rw [ball_recursion hd, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 2*ballVol (d-1) by positivity)]
end PlaneWave
