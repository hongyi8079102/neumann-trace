import ScoreCode
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Set
set_option maxHeartbeats 3200000

theorem loss_sound {v w u : P} {f g h : ℝ → ℝ} {n : ℕ}
    (a : ∀ s, Holds s v (f s)) (b : ∀ s, Holds s w (g s)) (c : ∀ s, Holds s u (h s))
    (ok : lossTest v w u n = true) :
    (∫ s in Ioc (0:ℝ) (3/20), f s) + (∫ s in Ioc (3/20:ℝ) (1/5), g s) +
      (∫ s in Ioc (1/5:ℝ) 16, h s) ≤ 1/10^7 := by
  simp only [lossTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,⟨⟨b1,b2⟩,b3⟩⟩,⟨⟨c1,c2⟩,c3⟩⟩,t⟩ := ok
  have x := integral_eq a (n:=n) ⟨a1,a2,a3⟩ (by decide : 0 ≤ 3)
  have y := integral_eq b (n:=n) ⟨b1,b2,b3⟩ (by decide : 3 ≤ 4)
  have z := integral_eq c (n:=n) ⟨c1,c2,c3⟩ (by decide : 4 ≤ 320)
  have e : ((4:ℕ):ℝ)/20 = 1/5 := by norm_num
  have l : ((320:ℕ):ℝ)/20 = 16 := by norm_num
  rw [e] at y
  rw [e,l] at z
  simp only [Nat.cast_zero,Nat.cast_ofNat,zero_div] at x y
  have D : 0 < common n := by rw [common,fac_eq];positivity
  have p : 0 < (common n:ℝ) * v.d * w.d * u.d :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr D) (Nat.cast_pos.mpr (a 0).1))
      (Nat.cast_pos.mpr (b 0).1)) (Nat.cast_pos.mpr (c 0).1)
  have r : (10:ℝ)^7*((positive v n 0 3:ℝ)*w.d*u.d + (positive w n 3 4:ℝ)*v.d*u.d +
      (positive u n 4 320:ℝ)*v.d*w.d) ≤
      (10:ℝ)^7*((negative v n 0 3:ℝ)*w.d*u.d + (negative w n 3 4:ℝ)*v.d*u.d +
      (negative u n 4 320:ℝ)*v.d*w.d) + (common n:ℝ)*v.d*w.d*u.d := by exact_mod_cast t
  rw [le_div_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_left ?_ p
  linear_combination r + (10:ℝ)^7*w.d*u.d*x + (10:ℝ)^7*v.d*u.d*y + (10:ℝ)^7*v.d*w.d*z

end GlobalDual
