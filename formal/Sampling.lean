import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Averaging a quadratic score over finite samples, without a law of
large numbers. All the finite diagonal terms are kept until the limit. -/
noncomputable section
namespace Sampling
open MeasureTheory Filter Topology
set_option maxHeartbeats 3000000
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def score (g : X → ℝ) (k : X → X → ℝ) {n : ℕ} (z : Fin n → X) : ℝ :=
  (∑ i, g (z i)) + ∑ i, ∑ j, k (z i) (z j)

omit [MeasurableSpace X] in
theorem append (g : X → ℝ) (k : X → X → ℝ) (hs : ∀ x y, k x y = k y x)
    {n : ℕ} (z : Fin n → X) (u : X) :
    score g k (Fin.cons u z) = g u + k u u + 2*(∑ i, k (z i) u) + score g k z := by
  unfold score
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
  have h : (∑ i, k u (z i)) = ∑ i, k (z i) u := Finset.sum_congr rfl (fun i _ => hs _ _)
  rw [h]
  ring

theorem average {k : X → X → ℝ} (hs : ∀ x y, k x y = k y x)
    (hk : ∀ x, Integrable (k x) μ) (hd : Integrable (fun x => k x x) μ)
    (hm : Integrable (fun x => ∫ y, k x y ∂μ) μ)
    (n : ℕ) {g : X → ℝ} {C : ℝ} (hg : Integrable g μ)
    (bound : ∀ z : Fin n → X, score g k z ≤ C) :
    (n:ℝ)*(∫ x, g x ∂μ) + n*(∫ x, k x x ∂μ) +
      (n:ℝ)*(n-1:ℝ)*(∫ x, ∫ y, k x y ∂μ ∂μ) ≤ C := by
  induction n generalizing g C with
  | zero =>
    simpa [score] using bound (Fin.elim0 : Fin 0 → X)
  | succ n ih =>
    let row := fun x => ∫ y, k x y ∂μ
    let g' := fun x => g x + 2*row x
    have small (z : Fin n → X) :
        score g' k z ≤ C - (∫ x, g x ∂μ) - ∫ x, k x x ∂μ := by
      have cost (x : X) : g x + k x x + 2*(∑ i, k (z i) x) + score g k z ≤ C := by
        rw [← append g k hs]
        exact bound _
      have ii := integrable_finset_sum Finset.univ (f:=fun i => k (z i)) (fun i _ => hk (z i))
      have i₁ : Integrable (fun x => g x + k x x) μ := hg.add hd
      have i₂ : Integrable (fun x => g x + k x x + 2*∑ i, k (z i) x) μ :=
        i₁.add (ii.const_mul 2)
      have u := integral_mono (i₂.add
        (integrable_const (score g k z))) (integrable_const C) cost
      simp only [Pi.add_apply] at u
      rw [integral_add i₂ (integrable_const _),
        integral_add i₁ (ii.const_mul 2),integral_add hg hd,integral_const_mul,
        integral_finset_sum _ (f:=fun i => k (z i)) (fun i _ => hk (z i))] at u
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at u
      have a : score g' k z = score g k z + 2*(∑ i, row (z i)) := by
        simp only [score,g',Finset.sum_add_distrib,Finset.mul_sum]
        ring
      rw [a]
      unfold row
      linarith only [u]
    have p := ih (hg.add (hm.const_mul 2)) small
    simp only [Pi.add_apply] at p
    rw [integral_add hg (hm.const_mul 2),integral_const_mul] at p
    push_cast
    linarith only [p]

theorem continuum {a : X → ℝ} {k : X → X → ℝ} {C : ℝ}
    (ha : Integrable a μ) (hs : ∀ x y, k x y = k y x)
    (hk : ∀ x, Integrable (k x) μ) (hd : Integrable (fun x => k x x) μ)
    (hm : Integrable (fun x => ∫ y, k x y ∂μ) μ)
    (bound : ∀ (n : ℕ) (z : Fin n → X) (s : ℝ), 0 ≤ s →
      2*s*(∑ i, a (z i)) - s^2*(∑ i, ∑ j, k (z i) (z j)) ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    2*t*(∫ x, a x ∂μ) - t^2*(∫ x, ∫ y, k x y ∂μ ∂μ) ≤ C := by
  let L := ∫ x, a x ∂μ
  let H := ∫ x, ∫ y, k x y ∂μ ∂μ
  let D := ∫ x, k x x ∂μ
  have aux (n : ℕ) (hn : 0 < n) :
      2*t*L-t^2*H+(1/(n:ℝ))*(t^2*(H-D)) ≤ C := by
    let s := t/(n:ℝ)
    let k' := fun x y => -(s^2)*k x y
    have ip : Integrable (fun x => ∫ y, k' x y ∂μ) μ := by
      simp only [k',integral_const_mul]
      exact hm.const_mul _
    have B (z : Fin n → X) : score (fun x => 2*s*a x) k' z ≤ C := by
      simp only [score,k',← Finset.mul_sum]
      linarith only [bound n z s (by unfold s; positivity)]
    have p := average μ (k:=k') (fun x y => by unfold k'; rw [hs x y])
      (fun x => (hk x).const_mul _) (hd.const_mul _) ip n (ha.const_mul _) B
    simp only [k', integral_const_mul] at p
    apply le_trans _ p
    unfold L H D s
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    apply le_of_eq
    field_simp
    ring
  have lim : Tendsto (fun n : ℕ => 2*t*L-t^2*H+(1/(n:ℝ))*(t^2*(H-D)))
      atTop (𝓝 (2*t*L-t^2*H)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.mul_const (t^2*(H-D))).const_add
      (2*t*L-t^2*H)
  exact le_of_tendsto lim (eventually_atTop.2 ⟨1,fun n hn => aux n hn⟩)
end Sampling
