import Base
noncomputable section
namespace Passage
open Real MeasureTheory Filter Topology
set_option maxHeartbeats 2000000

-- Compare the two integrands on the smaller lens, including all
-- exponential factors. A = s + y + t_y, a = s + y, t = v - y.
theorem moved {A a h t L : ℝ} (ha : 0 < a) (hA : a ≤ A)
    (ht : 0 ≤ t) (he : t ≤ h) (hL : 0 ≤ L) (x : ℝ) :
    (A+t/2)^2*exp (x+L*t) ≤ A^2*exp x * (exp (L*h)*(1+h/(2*a))^2) := by
  have hp := ha.trans_le hA
  have p : A+t/2 ≤ A*(1+h/(2*a)) := by
    have r := mul_le_mul hA he ht hp.le
    rw [mul_add,mul_one,← mul_div_assoc,add_le_add_iff_left,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [r]
  have q := exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hL)
  rw [exp_add]
  calc
    _ ≤ (A*(1+h/(2*a)))^2 * (exp x * exp (L*h)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) p 2)
        (mul_le_mul_of_nonneg_left q (exp_pos _).le) (by positivity) (by positivity)
    _ = _ := by ring

theorem cover {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g f : X → ℝ} {L M E : ℝ} (hi : Integrable g μ) (hj : Integrable f μ)
    (p : ∀ᵐ x ∂μ, g x ≤ f x * L) (h : 0 ≤ L)
    (a : (∫ x, f x ∂μ) ≤ M) (b : M*L < E) : (∫ x, g x ∂μ) < E := by
  have t := integral_mono_ae hi (hj.mul_const L) p
  rw [integral_mul_const] at t
  exact (t.trans (mul_le_mul_of_nonneg_right a h)).trans_lt b

-- For each d, a sequence of near maximizers has quotient at least C
-- in the limit. Reciprocals are represented by energies e.
theorem fixed_dimension {C m : ℝ} (hc : 0 ≤ C)
    {e err : ℕ → ℝ} (h : Tendsto err atTop (𝓝 0))
    (upper : ∀ᶠ n in atTop, C * e n ≤ 1 + err n)
    (lower : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, m - δ ≤ e n) : C*m ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(2*(C+1))
  have hd : 0 < δ := by unfold δ; positivity
  have near := h.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))
  obtain ⟨n,⟨hn,lo⟩,ne⟩ := ((upper.and (lower δ hd)).and near).exists
  have eq : δ*(2*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [eq,hd,hn,ne,mul_le_mul_of_nonneg_left lo hc]

-- The projections may vary with dimension. Their mass p tends to 1.
-- The accumulated error includes the approximate minimization, Schur
-- estimate and radial approximation. The lower energy bound is the
-- consequence of the continuous dual test on the projected vector.
theorem dimension_limit {m p err : ℕ → ℝ} {C D : ℝ}
    (hc : 0 ≤ C) (hd : 0 < D)
    (h : ∀ᶠ d in atTop, C*m d ≤ 1)
    (a : ∀ᶠ d in atTop, (p d)^2 / D ≤ m d + err d)
    (b : Tendsto p atTop (𝓝 1)) (c : Tendsto err atTop (𝓝 0)) :
    C ≤ D := by
  have lim : Tendsto (fun d => C*((p d)^2 / D - err d)) atTop (𝓝 (C/D)) := by
    simpa [mul_div_assoc] using (((b.pow 2).div_const D).sub c).const_mul C
  have bound : C/D ≤ 1 := le_of_tendsto lim (by
    filter_upwards [h,a] with d hd₁ hd₂
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hd₂) hc).trans hd₁)
  exact (div_le_one hd).mp bound

theorem decimal {C D : ℝ} (h : C ≤ D)
    (b : D ≤ 7325526097580223318967/10^22) : C < 3663/5000 := by
  exact (h.trans b).trans_lt (by norm_num)
end Passage
