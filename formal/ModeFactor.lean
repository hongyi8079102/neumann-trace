import Alternating
import Coercive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace GlobalDual
open Real Coercive PlaneWave Filter
open scoped Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def factor (j : ℝ) := weight j * exp (-(Y j/2)) / √(8*π*Y j) / 4
def cosine (x : ℝ) (n : ℕ) := x^(2*n) / ((2*n).factorial:ℝ)

theorem cos_bounds {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    (∑ i ∈ Finset.range 6, (-1)^i*cosine x i) ≤ cos x ∧
    cos x ≤ ∑ i ∈ Finset.range 7, (-1)^i*cosine x i := by
  have a : Antitone (cosine x) := by
    apply antitone_nat_of_succ_le
    intro i
    unfold cosine
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one p q (by omega))
      (by positivity) (by exact_mod_cast Nat.factorial_le (show 2*i ≤ 2*(i+1) by omega))
  have b : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1)^i*cosine x i) atTop (𝓝 (cos x)) := by
    simp only [cosine,← mul_div_assoc]
    exact (Real.hasSum_cos x).tendsto_sum_nat
  exact ⟨Antitone.alternating_series_le_tendsto b a 3,
    Antitone.tendsto_le_alternating_series b a 3⟩

theorem cos_at {j l u : ℝ} (p : 0 ≤ j) (h : j ≤ 3)
    (a : l ≤ ∑ i ∈ Finset.range 6, (-1)^i*cosine (3.14159265358979323847*j/25) i)
    (b : (∑ i ∈ Finset.range 7, (-1)^i*cosine (3.14159265358979323846*j/25) i) ≤ u) :
    l ≤ cos (π*j/25) ∧ cos (π*j/25) ≤ u := by
  constructor
  · refine (a.trans (cos_bounds (by positivity) (by linarith)).1).trans ?_
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt_three])
      (by gcongr;exact pi_lt_d20.le)
  · refine le_trans ?_ ((cos_bounds (by positivity) (by linarith)).2.trans b)
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [pi_pos]) (by gcongr;exact pi_gt_d20.le)

theorem factor_bound {j s t l u a b w : ℝ} (h : 0 < j)
    (p : s ≤ 2*sin (π*j*(12/25))^2) (q : 2*sin (π*j*(12/25))^2 ≤ t)
    (sl : 0 ≤ s) (el : 0 ≤ l) (al : 0 ≤ a) (wl : 0 ≤ w-5/10^11)
    (e : l ≤ exp (-(Y j/2))) (f : exp (-(Y j/2)) ≤ u)
    (i : a^2 ≤ 8*3.14159265358979323846*Y j)
    (k : 8*3.14159265358979323847*Y j ≤ b^2) (bp : 0 ≤ b)
    (r : (w-5/10^11)*(3.14159265358979323847^2*j^2*(12/25)*b*4) ≤ s*l)
    (z : t*u ≤ (w+5/10^11)*(3.14159265358979323846^2*j^2*(12/25)*a*4)) :
    |factor j - w| ≤ 5/10^11 := by
  have y : 0 < Y j := by unfold Y;positivity
  have d : a ≤ √(8*π*Y j) := le_sqrt al (by positivity) |>.mpr
    (i.trans (by gcongr;exact pi_gt_d20.le))
  have g : √(8*π*Y j) ≤ b := sqrt_le_iff.mpr ⟨bp,
    le_trans (by gcongr;exact pi_lt_d20.le) k⟩
  have wp : 0 ≤ w+5/10^11 := by linarith
  have wp' : 0 ≤ t := sl.trans (p.trans q)
  unfold factor weight
  rw [div_mul_eq_mul_div,div_div,div_div,← mul_assoc (π^2*j^2*(12/25))]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add',div_le_iff₀ (by positivity)]
    exact (mul_le_mul q f (exp_pos _).le wp').trans
      (z.trans (by gcongr;exact pi_gt_d20.le))
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    exact (le_trans (by gcongr;exact pi_lt_d20.le) r).trans
      (mul_le_mul p e el (sl.trans p))

end GlobalDual
