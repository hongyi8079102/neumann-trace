import ArcVolume

noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 3200000

def wallisFactor (x : ℝ) := 1 + 1/(4*x) + 1/(16*x^2)

def wallisLower (d : ℕ) := (d:ℝ)*sineCap 0 d ^ 2 * wallisFactor d ^ 2

theorem wallis_step (n : ℕ) :
    sineCap 0 (n+2) = (n+1:ℝ)*sineCap 0 n / (n+2:ℝ) := by
  rw [sineCap,zero_mul,sub_zero]

theorem wallis_pair (n : ℕ) :
    (n+1:ℝ)*sineCap 0 n*sineCap 0 (n+1) = π/2 := by
  induction n with
  | zero => simp [sineCap,arccos_zero]
  | succ n ih =>
    rw [wallis_step n, ← ih]
    push_cast
    field_simp
    ring

theorem wallis_mono (n : ℕ) : sineCap 0 (n+1) ≤ sineCap 0 n := by
  have i (a : ℕ) := (continuous_sin.pow a).intervalIntegrable 0 (arccos 0) (μ:=volume)
  rw [← sine_cap_integral le_rfl zero_le_one,← sine_cap_integral le_rfl zero_le_one]
  apply intervalIntegral.integral_mono_on (arccos_nonneg _) (i _) (i _)
  intro r hr
  have s := sin_nonneg_of_nonneg_of_le_pi hr.1 (hr.2.trans (arccos_le_pi _))
  exact pow_le_pow_of_le_one s (sin_le_one r) (by omega)

theorem wallis_correction {x : ℝ} (h : 0 < x) :
    (x+1)^2*wallisFactor (x+2)^2 ≤ x*(x+2)*wallisFactor x^2 := by
  have e : (x*(x+2)*wallisFactor x^2 - (x+1)^2*wallisFactor (x+2)^2) *
      (256*x^3*(x+2)^4) =
      64*x^6+576*x^5+2016*x^4+3287*x^3+2256*x^2+336*x+32 := by
    unfold wallisFactor
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < 256*x^3*(x+2)^4 by positivity)
  rw [e]
  positivity

theorem wallis_down {n : ℕ} (h : 0 < n) : wallisLower (n+2) ≤ wallisLower n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  unfold wallisLower
  rw [wallis_step]
  push_cast
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have t := mul_le_mul_of_nonneg_right (wallis_correction p) (sq_nonneg (sineCap 0 n))
  linear_combination ((n:ℝ)+2)*t

theorem wallis_lower {d : ℕ} (h : 0 < d) : π/2 ≤ wallisLower d := by
  have step (k : ℕ) : wallisLower (d+2*k) ≤ wallisLower d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show d+2*(k+1)=d+2*k+2 by omega]
      exact (wallis_down (by omega)).trans ih
  have est (n : ℕ) : (n:ℝ)*(π/2) ≤ (n+1:ℝ)*wallisLower n := by
    have p := full_cap_positive (n+1)
    rw [Nat.add_sub_cancel] at p
    have a := mul_le_mul_of_nonneg_left (wallis_mono n) (show 0 ≤ (n+1:ℝ)*sineCap 0 n by positivity)
    rw [wallis_pair] at a
    have b : (1:ℝ) ≤ wallisFactor n := by
      unfold wallisFactor
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    unfold wallisLower
    calc
      _ ≤ (n:ℝ)*((n+1:ℝ)*sineCap 0 n*sineCap 0 n) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = (n+1:ℝ)*((n:ℝ)*sineCap 0 n^2*1^2) := by ring
      _ ≤ _ := by gcongr
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt (wallisLower d / (π/2-wallisLower d))
  have big := (div_lt_iff₀ (sub_pos.mpr bad)).mp hk
  have b := (est (d+2*k)).trans (mul_le_mul_of_nonneg_left (step k) (by positivity))
  push_cast at b
  linarith only [big,b,mul_nonneg (show 0 ≤ (d:ℝ)+k by positivity) (sub_pos.mpr bad).le]
end PlaneWave
