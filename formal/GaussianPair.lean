import StripeSeries

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

def pairHeat (μ : Measure (E d)) (k : EP d → ℝ) (a : ℝ) :=
  covScale d * ∫ z, k z * ((π/a)^((d:ℝ)/2) * exp (-‖z.1-z.2‖^2/(4*a))) ∂μ.prod μ

variable {μ : Measure (E d)} [IsProbabilityMeasure μ]

theorem damp_model {k : EP d → ℝ} (hk : Continuous k) (i : Integrable k (μ.prod μ))
    {a : ℝ} (ha : 0 < a) : modelEnergy μ k (damp a) = pairHeat μ k a := by
  let F := fun (x : E d) (z : EP d) => damp a x * (k z * cos ⟪z.1-z.2,x⟫)
  have j : Integrable (Function.uncurry F) (volume.prod (μ.prod μ)) := by
    refine ((damp_int ha).mul_prod i).mono (by unfold Function.uncurry F damp; fun_prop)
      (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry,F,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (abs_nonneg _)
  have e (x : E d) : damp a x * signal μ k x = ∫ z, F x z ∂μ.prod μ :=
    (integral_const_mul _ _).symm
  simp only [modelEnergy,e,pairHeat]
  rw [integral_integral_swap j]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [F,mul_left_comm (damp a _) (k _),integral_const_mul]
  rw [← damp_cos ha]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only; rw [real_inner_comm]

theorem heat_nonneg (μ : Measure (E d)) {a : ℝ} (ha : 0 < a) : 0 ≤ pairHeat μ clipK a := by
  apply mul_nonneg (covScale_nonneg _) (integral_nonneg fun z => ?_)
  exact mul_nonneg (zero_le_one.trans (clipped_one z)) (by positivity)

def firstThree (μ : Measure (E d)) :=
  ∑ j ∈ Finset.range 3, stripeWeight j * pairHeat μ clipK (rate d j)

theorem three_lower [NeZero d] (supp : ∀ᵐ p ∂μ, ‖p‖ < 1) :
    firstThree μ ≤ modelEnergy μ clipK stripeCorr := by
  have i : Integrable clipK (μ.prod μ) := pair_integrable supp clipped_cont
  let T := fun j x => harmonic j x * signal μ clipK x
  let B := fun j x => harmonic j x * ‖signal μ clipK x‖
  have hs : ∀ x : E d, HasSum (fun j => T j x) (stripeCorr x * signal μ clipK x) :=
    fun x => (harmonic_sum x).hasSum.mul_right _
  have hb : Integrable (fun x : E d => ∑' j, B j x) := by
    have g := (cov_model_int stripe_int i).norm
    have q (x : E d) : 0 ≤ stripeCorr x := tsum_nonneg fun j => harmonic_nonneg j x
    simp only [B,tsum_mul_right]
    simpa only [norm_mul,Real.norm_eq_abs (stripeCorr _),abs_of_nonneg (q _)] using g
  have sc := signal_cont i
  have t : HasSum (fun j => ∫ x, T j x) (∫ x, stripeCorr x * signal μ clipK x) := by
    refine hasSum_integral_of_dominated_convergence B
      (fun j => by unfold T harmonic damp; fun_prop) ?_ ?_ hb (Eventually.of_forall hs)
    · intro j
      refine Eventually.of_forall fun x => ?_
      simp only [T,B,norm_mul,Real.norm_eq_abs (harmonic _ _),abs_of_nonneg (harmonic_nonneg j x)]
      exact le_rfl
    · exact Eventually.of_forall fun x => (harmonic_sum x).mul_right _
  have m := t.mul_left (covScale d)
  have e (j : ℕ) : covScale d * (∫ x, T j x) =
      stripeWeight j * pairHeat μ clipK (rate d j) := by
    rw [← damp_model (k := clipK) clipped_cont i (rate_positive (d := d) j)]
    simp only [T,harmonic,mul_assoc,integral_const_mul,modelEnergy]
    ring
  simp_rw [e] at m
  exact (m.summable.sum_le_tsum _ (fun j _ =>
    mul_nonneg (stripe_nonneg j) (heat_nonneg μ (rate_positive j)))).trans_eq m.tsum_eq
end PlaneWave
