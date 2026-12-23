import HighIntegral
import QuarticMoment
import Planar

noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 3200000
variable {d : ℕ}

def bandMinimum (s u z : ℝ) :=
  min (gaussianMoment s u 0) (bandQuartic (gaussianMoment s u) z)

def quarticTest (s u z : ℝ) : Prop :=
  gaussianFactor s * exp ((2143/20000-1/2)*u^2) * bandMinimum s u z <
    5000/3617 * Envelope.H (213/1000) (4857/10000) (11/100) (2143/20000) (u^2) * bandReserve z

def bandCheck (l r s : ℝ) : Prop :=
  ∀ z : ℝ, l ≤ 1000*z → 1000*z ≤ r → ∀ u : ℝ, 0 ≤ u → u ≤ 7 → quarticTest s u z

def fourBands : Prop :=
  bandCheck 0 5 0.23304 ∧ bandCheck 5 13 0.23367 ∧
  bandCheck 13 21 0.23436 ∧ bandCheck 21 24 0.23493

theorem band_minimum [NeZero d] (hd : 42 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    bandReserve (1/d)*scalarLens d y ≤
      gaussianFactor (offset d)*exp (-(y/2))*bandMinimum (offset d) (√y) (1/d) := by
  unfold bandMinimum
  rw [mul_min_of_nonneg _ _ (by unfold gaussianFactor; positivity)]
  apply le_min
  · have a := gaussian_comparison hd hy (fun _ => 1) (fun _ => min_le_left _ _)
      (by simpa using gaussian_integrable (offset d) (sqrt_nonneg y) 0)
    simpa [gaussianMoment] using a
  · have h := quartic_integral (offset d) (1/d) (sqrt_nonneg y)
    rw [← h.2]
    exact gaussian_comparison hd hy (densityPoly (1/d)) (fun _ => min_le_right _ _) h.1

theorem band_at_dimension (h : fourBands) (hd : 42 ≤ d) {u : ℝ} (hu : 0 ≤ u) (hi : u ≤ 7) :
    quarticTest (offset d) u (1/d) := by
  have a : (42:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have b : (1000:ℝ)/d ≤ 24 := (div_le_iff₀ dp).mpr (by linarith)
  have e : (1000:ℝ)*(1/d) = 1000/d := by ring
  unfold offset
  rw [if_neg (by omega),if_neg (by omega)]
  split_ifs with k l m
  · exact h.1 _ (by positivity) (by rwa [e]) u hu hi
  · exact h.2.1 _ (by rw [e]; linarith) (by rwa [e]) u hu hi
  · exact h.2.2.1 _ (by rw [e]; linarith) (by rwa [e]) u hu hi
  · exact h.2.2.2 _ (by rw [e]; linarith) (by rwa [e]) u hu hi

theorem high_of_bands (h : fourBands) : highChecks := by
  intro d inst hd y hy _ hy'
  have a := band_at_dimension h hd (sqrt_nonneg y)
    ((sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩) : √y ≤ 7)
  unfold quarticTest at a
  rw [sq_sqrt hy] at a
  have b := mul_lt_mul_of_pos_left a (exp_pos (-(2143/20000)*y))
  have c : exp (-(2143/20000)*y) * exp ((2143/20000-1/2)*y) = exp (-(y/2)) := by
    rw [← exp_add]; congr 1; ring
  rw [← mul_assoc,mul_left_comm (exp _) (gaussianFactor _) _,c] at b
  have p := reserve_positive (show 0 < 1/(d:ℝ) by positivity) (band_parameters hd).2.2
  apply lt_of_mul_lt_mul_left _ p.le
  refine (band_minimum hd hy).trans_lt ?_
  unfold comparison tau mix beta delta
  simp only [if_neg (show ¬d ≤ 32 by omega),if_neg (show ¬d ≤ 41 by omega)]
  linarith only [b]

theorem lower_bounds_of_certificates
    (finite : ∀ d : ℕ, 3 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d)
    (bands : fourBands) : CountingClaim ∧ 3617/5000 ≤ traceConstant :=
  lower_bounds_above_two finite (high_of_bands bands)
end PlaneWave
