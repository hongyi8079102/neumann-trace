import Phase
import Gaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace Lower
open MeasureTheory Real SP24 ProbabilityTheory
set_option maxHeartbeats 3000000

theorem normalized_phase {v τ y : ℝ} (h : v^2 = 6 * τ * y) :
    phi v = 2 * exp (-τ * y) - exp (-4*τ*y) := by
  unfold phi
  rw [h]
  ring_nf

theorem positive_phase (x : ℝ) : 0 < phi x := by
  have h := Real.exp_le_exp.mpr (show -2*x^2/3 ≤ -(x^2)/6 by nlinarith [sq_nonneg x])
  unfold phi
  linarith only [h, Real.exp_pos (-(x^2)/6)]


theorem heat (a b c β : ℝ) (hc : 0 < c) (h : 8/9*b^2 ≤ (1-a)*c) :
    a+16/9*β*b - 8/9*β^2*c ≤ 1 := by
  apply le_of_mul_le_mul_right _ hc
  linarith only [h,sq_nonneg (b-β*c)]

-- Continuation of the three positive moment equations.
theorem mass_chain (x₀ x₁ x₂ x₃ x₄ a w z s : ℝ)
    (ha : 0 < a) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (h4 : 0 ≤ x₄)
    (h0 : a*x₀ = 1+w*x₁) (h1 : (a+2*z)*x₁ = x₀+w*x₂)
    (h2 : (a+4*z)*x₂ = 2*x₁+w*x₃) (h3 : (a+6*z)*x₃ = 3*x₂+w*x₄)
    (N D H : ℝ) (hN : N = (a+4*z)*(a+6*z)-3*w)
    (hD : D = (a+2*z)*N-2*w*(a+6*z)) (hH : H = a*D-w*N)
    (hpos : 0 < H) :
    (s*D+N)/H ≤ s*x₀+x₁ := by
  have p1 : N*x₂ = 2*(a+6*z)*x₁+w^2*x₄ := by
    rw [hN]
    linarith only [congrArg (fun t : ℝ => (a+6*z)*t) h2, congrArg (fun t : ℝ => w*t) h3]
  have p2 : D*x₁ = N*x₀+w^3*x₄ := by
    rw [hD]
    linarith only [congrArg (fun t : ℝ => N*t) h1, congrArg (fun t : ℝ => w*t) p1]
  have p3 : H*x₀ = D + w^4*x₄ := by
    rw [hH]
    linarith only [congrArg (fun t : ℝ => D*t) h0, congrArg (fun t : ℝ => w*t) p2]
  have p4 : H*x₁ = N + a*w^3*x₄ := by
    rw [hH]
    linarith only [congrArg (fun t : ℝ => N*t) h0, congrArg (fun t : ℝ => a*t) p2]
  rw [div_le_iff₀ hpos]
  have hp : 0 ≤ s*w^4*x₄+a*w^3*x₄ := by positivity
  linarith only [hp,p4,congrArg (fun t : ℝ => s*t) p3]

variable {Y : Type*} [MeasurableSpace Y] {P₀ : Measure Y} [IsProbabilityMeasure P₀]

theorem strict_average {k u : Y → ℝ}
    (hi : Integrable k P₀) (hj : Integrable (fun y => u y) P₀)
    (h : ∀ y, k y < 5000/3617 * u y) :
    (∫ y, k y ∂P₀) < 5000/3617 * (∫ y, u y ∂P₀) := by
  let g := fun y => 5000/3617 * u y - k y
  have hg : ∀ y, 0 < g y := fun y => sub_pos.mpr (h y)
  have i : Integrable g P₀ := (hj.const_mul (5000/3617)).sub hi
  have s : Function.support g = Set.univ :=
    Set.eq_univ_of_forall (fun y => (hg y).ne')
  have b := (integral_pos_iff_support_of_nonneg (fun y => (hg y).le) i).mpr (by rw [s]; simp)
  unfold g at b
  rw [integral_sub (hj.const_mul _) hi,integral_const_mul] at b
  exact sub_pos.mp b

/-- Only the two mean bounds enter the strict comparison. -/
theorem comparison (P : Measure Y) [IsProbabilityMeasure P]
    (k u ψ : Y → ℝ) (mk : Measurable k) (hk : ∀ y, 0 ≤ k y)
    (mu : Measurable u) (iψ : Integrable ψ P)
    (a : (∫ y, phi (u y) ∂P) ≤ 1) (b : (∫ y, ψ y ∂P) ≤ 1)
    (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (bound : ∀ y, k y < 5000/3617 * ((1-m)*phi (u y) + m*ψ y)) :
    (∫ y, k y ∂P) < 5000/3617 := by
  have hj : Integrable (fun y => phi (u y)) P := by
    apply Integrable.of_bound (by unfold phi; fun_prop) 2
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_of_pos (positive_phase _)]
    unfold phi
    linarith only [Real.exp_le_one_iff.mpr (show -(u y)^2/6 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)),
      Real.exp_pos (-2*(u y)^2/3)]
  have j : Integrable (fun y => (1-m)*phi (u y) + m*ψ y) P :=
    (hj.const_mul _).add (iψ.const_mul _)
  have ik : Integrable k P := (j.const_mul (5000/3617)).mono' mk.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hk y)]; exact (bound y).le)
  have h := strict_average ik j bound
  rw [integral_add (hj.const_mul _) (iψ.const_mul _), integral_const_mul, integral_const_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hm'),mul_le_mul_of_nonneg_left b hm]
end Lower
