import Base
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Upper
open MeasureTheory Real
set_option maxHeartbeats 3000000

def K (s t y : ℝ) := (s+t+2*y)^2/(4*s*t)

theorem decomp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y : ℝ) :
    K s t y = (1+y/s)*(1+y/t)+(s-t)^2/(4*s*t) := by
  unfold K
  field_simp
  ring

theorem atleast {s t y : ℝ} (hs : 0 < s) (ht : 0 < t) (hy : 0 ≤ y) :
    1 ≤ K s t y := by
  rw [decomp hs ht]
  have h := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (div_nonneg hy hs.le) : (1:ℝ) ≤ 1+y/s)
    (le_add_of_nonneg_right (div_nonneg hy ht.le) : (1:ℝ) ≤ 1+y/t)
  exact h.trans (le_add_of_nonneg_right (by positivity))

theorem lower_side {s c t y : ℝ} (hs : 0 < s) (hx : s ≤ c) (h : c ≤ t) (hy : 0 ≤ y) :
    K c t y ≤ K s t y := by
  have hc := hs.trans_le hx
  have ht := hc.trans_le h
  have hh : s*c ≤ (t+2*y)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hc.le (by positivity)
  unfold K
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ 4*t*(c-s) from
    mul_nonneg (by positivity) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hh)]

theorem cutoff {s t c y : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hy : 0 ≤ y) :
    K (max c s) (max c t) y ≤ K s t y := by
  rcases le_total s c with h|h <;> rcases le_total t c with g|g
  · rw [max_eq_left h,max_eq_left g,decomp hc hc,decomp hs ht,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul (add_le_add le_rfl (div_le_div_of_nonneg_left hy hs h))
      (add_le_add le_rfl (div_le_div_of_nonneg_left hy ht g)) (by positivity) (by positivity)
  · rw [max_eq_left h,max_eq_right g]
    exact lower_side hs h g hy
  · rw [max_eq_right h,max_eq_left g]
    have symm (x z : ℝ) : K x z y = K z x y := by unfold K; ring
    rw [symm s c,symm s t]
    exact lower_side ht g h hy
  · rw [max_eq_right h,max_eq_right g]

theorem hs_point {t v c : ℝ} (_ht : 0 ≤ t) (hv : 0 ≤ v) (hc : 0 < c) :
    let S := max c (t+v)
    let T := max c t
    (S-T)^4/(S^2*T^2) ≤ v^2/T^2 := by
  intro S T
  have hp : 0 < S := lt_of_lt_of_le hc (le_max_left _ _)
  have hq : 0 < T := lt_of_lt_of_le hc (le_max_left _ _)
  have h : T ≤ S := max_le_max le_rfl (le_add_of_nonneg_right hv)
  have l : S-T ≤ v := by
    have z : S ≤ T+v := max_le (by have := le_max_left c t; unfold T; linarith)
      (add_le_add (le_max_right c t) le_rfl)
    linarith
  have u : S-T ≤ S := sub_le_self _ hq.le
  have b : (S-T)^2 ≤ v*S := by
    rw [sq]
    exact mul_le_mul l u (sub_nonneg.mpr h) hv
  have w := pow_le_pow_left₀ (sq_nonneg _) b 2
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hq)) (sq_pos_of_pos hq)]
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg T)]

theorem positive_part {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    2*y*x-γ*x^2 ≤ (max 0 y)^2/γ := by
  rw [le_div_iff₀ hγ]
  have h := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) y) (mul_nonneg hx hγ.le)
  linarith only [sq_nonneg (max 0 y - γ*x),h]

-- B represents A - gamma I. Only the two properties used for this
-- pair of functions enter, without any finite-dimensional hypothesis.
theorem integral_dual {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {γ : ℝ} (hγ : 0 < γ) {x u a bx bu : X → ℝ}
    (pos : ∀ᵐ t ∂μ, 0 ≤ x t)
    (i₁ : Integrable (fun t => 2*a t*x t-(bx t+γ*x t)*x t) μ)
    (i₂ : Integrable (fun t => bu t*u t) μ)
    (i₃ : Integrable (fun t => max 0 (a t-bu t) ^ 2) μ)
    (i₄ : Integrable (fun t => (bx t-bu t)*(x t-u t)) μ)
    (i₅ : Integrable (fun t => bu t*x t-bx t*u t) μ)
    (semidef : 0 ≤ ∫ t, (bx t-bu t)*(x t-u t) ∂μ)
    (symm : (∫ t, bu t*x t-bx t*u t ∂μ) = 0) :
    (∫ t, 2*a t*x t-(bx t+γ*x t)*x t ∂μ) ≤ (∫ t, bu t*u t ∂μ) +
      (∫ t, max 0 (a t-bu t)^2 ∂μ)/γ := by
  have i₆ : Integrable (fun t => max 0 (a t-bu t)^2/γ) μ := i₃.div_const γ
  have h := integral_mono_ae ((i₁.add i₄).sub i₅) (i₂.add i₆)
    (pos.mono (fun t hz => by
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith only [positive_part (y := a t-bu t) hγ hz]))
  simp only [Pi.add_apply, Pi.sub_apply] at h
  have ia : Integrable (fun t => 2*a t*x t-(bx t+γ*x t)*x t+(bx t-bu t)*(x t-u t)) μ :=
    i₁.add i₄
  rw [integral_sub ia i₅,integral_add i₁ i₄,integral_add i₂ i₆,integral_div,symm] at h
  linarith only [h,semidef]

theorem ray {m e bound : ℝ} (hm : 0 ≤ m) (he : 0 < e)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*m-t^2*e ≤ bound) : m^2/e ≤ bound := by
  have hi := h (m/e) (div_nonneg hm he.le)
  convert hi using 1
  field_simp
  ring

theorem angular_projection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (x y : V)
    (h₁ : inner ℝ (A x) y = 0) (h₂ : inner ℝ (A y) x = 0)
    (h : 0 ≤ inner ℝ (A y) y) :
    inner ℝ (A x) x ≤ inner ℝ (A (x+y)) (x+y) := by
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,h₁,h₂]
  linarith

end Upper
