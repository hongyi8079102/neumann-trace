import Quadrant

noncomputable section
namespace PlaneWave
open Real Set MeasureTheory
set_option maxHeartbeats 2800000

def bandWeight (t : ℝ) := (exp (-0.93*t)+0.028)*(1-exp (-13.25*t))

def gaussianWeight (u : ℝ) (x : ℝ × ℝ) :=
  bandWeight x.2 * bandWeight (x.2+2*u*x.1) * exp (-x.1^2/2-u*x.1-x.2)

def gaussianTerm (s u : ℝ) (j : ℕ) (x : ℝ × ℝ) :=
  (s+u^2+x.2+u*x.1)^2 * (sectionQ u x.1 x.2-3)^j * gaussianWeight u x

def gaussianMoment (s u : ℝ) (j : ℕ) := ∫ x, gaussianTerm s u j x ∂quadrant

theorem window_high {d : ℕ} (hd : 42 ≤ d) {t : ℝ} (ht : 0 < t) :
    window d t = bandWeight t := by
  simp only [window,if_pos ht,profile,if_neg (show ¬d ≤ 41 by omega),bandWeight]

theorem band_weight_bound {t : ℝ} (ht : 0 < t) : 0 ≤ bandWeight t ∧ bandWeight t ≤ 11/10 := by
  rw [← window_high (d:=42) le_rfl ht]
  exact ⟨window_nonneg _ _,window_bound le_rfl _⟩

theorem gaussian_poly {u : ℝ} (hu : 0 ≤ u) {f : ℝ × ℝ → ℝ} (h : PolyVT f) :
    Integrable (fun x => f x * gaussianWeight u x) quadrant := by
  refine poly_integrable (w:=gaussianWeight u) h (by unfold gaussianWeight bandWeight; fun_prop) ?_
  intro v t hv ht
  have l := band_weight_bound ht
  have r := band_weight_bound (show 0 < t+2*u*v by positivity)
  have m := mul_le_mul l.2 r.2 r.1 (by norm_num)
  have e : exp (-v^2/2-u*v-t) ≤ exp (-(1/2)*v^2)*exp (-t) := by
    rw [← exp_add,exp_le_exp]
    linarith [mul_nonneg hu hv.le]
  dsimp only [gaussianWeight]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg l.1 r.1) (exp_pos _).le)]
  exact mul_le_mul (m.trans (by norm_num)) e (exp_pos _).le (by norm_num)

theorem section_polynomial (u : ℝ) : PolyVT (fun x => sectionQ u x.1 x.2-3) :=
  ((((poly_const u).add poly_first).pow 2).add
    ((poly_const 2).mul poly_second)).add (poly_const (-3))

theorem amplitude_polynomial (s u : ℝ) : PolyVT (fun x => s+u^2+x.2+u*x.1) :=
  ((poly_const (s+u^2)).add poly_second).add ((poly_const u).mul poly_first)

theorem gaussian_integrable (s : ℝ) {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    Integrable (gaussianTerm s u j) quadrant :=
  gaussian_poly hu (((amplitude_polynomial s u).pow 2).mul ((section_polynomial u).pow j))
end PlaneWave
