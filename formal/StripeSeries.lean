import CovEnergy
import Coercive

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

def stripeWeight (j : ℕ) := Coercive.weight ((j:ℝ)+1)
def rate (d j : ℕ) := 2 * Coercive.Y ((j:ℝ)+1) / (d:ℝ)^2
def harmonic (j : ℕ) (x : E d) := stripeWeight j * damp (rate d j) x
def stripeCorr (x : E d) := ∑' j, harmonic j x

theorem stripe_nonneg (j : ℕ) : 0 ≤ stripeWeight j := by
  unfold stripeWeight Coercive.weight; positivity

theorem stripe_bound (n : ℕ) :
    (∑ j ∈ Finset.range n, stripeWeight j) ≤ 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0 < (n:ℝ)+1 := by positivity
    have t : 25/(54*((n:ℝ)+1)^2) ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have u : stripeWeight n ≤ _ := (Coercive.weight_le p).trans t
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,u]

theorem rate_positive [NeZero d] (j : ℕ) : 0 < rate d j := by
  have h : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold rate Coercive.Y; positivity

theorem harmonic_nonneg (j : ℕ) (x : E d) : 0 ≤ harmonic j x :=
  mul_nonneg (stripe_nonneg j) (exp_pos _).le

theorem stripe_partial (n : ℕ) (x : E d) :
    (∑ j ∈ Finset.range n, harmonic j x) ≤ damp (rate d 0) x := by
  have p (j : ℕ) : damp (rate d j) x ≤ damp (rate d 0) x := by
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply neg_le_neg
    unfold rate Coercive.Y
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simp only [Nat.cast_zero,zero_add]
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  refine le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (p j) (stripe_nonneg j)) ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (exp_pos _).le ((stripe_bound n).trans (sub_le_self _ (by positivity)))

theorem harmonic_sum (x : E d) : Summable (fun j => harmonic j x) :=
  summable_of_sum_range_le (fun j => harmonic_nonneg j x) (fun n => stripe_partial n x)

theorem stripe_int [NeZero d] : Integrable (stripeCorr (d:=d)) := by
  have m : Measurable (stripeCorr (d:=d)) := by
    apply measurable_of_tendsto_metrizable (f:=fun n x => ∑ j ∈ Finset.range n, harmonic j x)
      (fun n => by unfold harmonic damp; fun_prop)
    exact tendsto_pi_nhds.mpr fun x => (harmonic_sum x).hasSum.tendsto_sum_nat
  apply (damp_int (d:=d) (rate_positive (d:=d) 0)).mono' m.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [stripeCorr,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun j => harmonic_nonneg j x)]
    exact (harmonic_sum x).tsum_le_of_sum_range_le fun n => stripe_partial n x
end PlaneWave
