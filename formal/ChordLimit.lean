import Sweep
import PairFatou
import CovIdentity
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {d : ℕ} {V : Set (E d)} {u : State V} {M δ : ℝ}

/-- The derivative bound need only hold eventually on each fixed half chord. -/
structure Regular (V : Set (E d)) (u : State V) (M : ℝ) where
  F : ℕ → E d → ℂ
  G : ℕ → E d → ℝ
  smooth : ∀ n, ContDiff ℝ 1 (F n)
  cont : ∀ n, Continuous (G n)
  nn : ∀ n x, 0 ≤ G n x
  int : ∀ n, Integrable (G n)
  mass : ∀ n, ∫ x, G n x ≤ M
  approx : ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => F n x) atTop (𝓝 (u x))
  control : ∀ x ∈ V, ∀ y ∈ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, ∀ v : E d,
    ‖fderiv ℝ (F n) (path x y t) v‖^2 ≤ ‖v‖^2 * G n (path x y t)

variable (a : Regular V u M) (p : fits V δ)
include a p in
theorem one_side {x y} (hx : x ∈ V) (hy : y ∈ V) :
    ∀ᶠ n in atTop, ‖a.F n (path x y 1) - a.F n x‖^2 ≤ δ^2 * cost (a.G n) x y := by
  filter_upwards [a.control x hx y hy] with n h
  apply half_estimate (a.cont n) (a.smooth n)
  intro t ht
  exact (h t ht _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ((step_norm x y).trans (p x hx y hy).le) _) (a.nn n _))

include a p in
theorem both_sides {x y} (hx : x ∈ V) (hy : y ∈ V) :
    ∀ᶠ n in atTop, oscillation (a.F n) (x,y) ≤
      2*δ^2 * (cost (a.G n) x y + cost (a.G n) y x) := by
  filter_upwards [one_side a p hx hy,one_side a p hy hx] with n h k
  rw [path_end y] at k
  have e := dist_triangle (a.F n x) (a.F n (path x y 1)) (a.F n y)
  rw [dist_comm (a.F n x) (a.F n (path x y 1))] at e
  simp only [dist_eq_norm] at e
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans ?_
  nlinarith only [h,k,sq_nonneg (‖a.F n (path x y 1)-a.F n x‖ - ‖a.F n (path x y 1)-a.F n y‖)]

include a p in
theorem approximation (h : Bornology.IsBounded V) (m : MeasurableSet V) :
    ∃ c : ℂ, (∫ x in V, ‖u x-c‖^2) ≤ 4 * 2^d * δ^2 * M := by
  let μ := volume.restrict V
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  let f (n : ℕ) (z : E d × E d) := cost (a.G n) z.1 z.2
  have j (n : ℕ) : Integrable (f n) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact on_bounded (h.prod h) (cost_cont (a.cont n))
  have pos : 0 ≤ M := (integral_nonneg (a.nn 0)).trans (a.mass 0)
  apply select_constant (Lp.memLp u) (by positivity)
  refine eventual_bound (a:=fun n => oscillation (a.F n))
    (b:=fun n z => 2*δ^2 * (f n z + f n z.swap))
    (osc_int (Lp.memLp u)) (fun _ => sq_nonneg _)
    (fun n => ((j n).add (j n).swap).const_mul _) (fun n z => mul_nonneg (by positivity)
      (add_nonneg (cost_pos (a.nn n) _ _) (cost_pos (a.nn n) _ _))) ?_ ?_ ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.approx,
      Measure.quasiMeasurePreserving_snd.ae a.approx] with z hx hy
    exact (hx.sub hy).norm.pow 2
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) m),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ:=volume) m)] with z hx hy
    exact both_sides a p hx hy
  · intro n
    have js : Integrable (fun z => f n z.swap) (μ.prod μ) := (j n).swap
    rw [integral_const_mul,integral_add (j n) js,integral_prod_swap (f n)]
    simp only [Measure.real,Measure.restrict_apply_univ]
    have b : ∫ z, f n z ∂μ.prod μ ≤ volume.real V * (2^d * M) :=
      (cost_total h (a.cont n) (a.nn n) (a.int n)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a.mass n) (by positivity))
          ENNReal.toReal_nonneg)
    exact (mul_le_mul_of_nonneg_left (add_le_add b b) (by positivity : 0 ≤ 2*δ^2)).trans
      (by unfold Measure.real;exact le_of_eq (by ring))

end Rellich
