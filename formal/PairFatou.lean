import WeakCut
import Mathlib.MeasureTheory.Integral.Average
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxHeartbeats 1500000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem eventual_bound {f : X → ℝ} {a b : ℕ → X → ℝ} {C : ℝ}
    (h : Integrable f μ) (p : ∀ x, 0 ≤ f x)
    (k : ∀ j, Integrable (b j) μ) (n : ∀ j x, 0 ≤ b j x)
    (l : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (f x)))
    (e : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, a j x ≤ b j x)
    (u : ∀ j, ∫ x, b j x ∂μ ≤ C) : ∫ x, f x ∂μ ≤ C := by
  have v : 0 ≤ C := (integral_nonneg (n 0)).trans (u 0)
  rw [← ENNReal.ofReal_le_ofReal_iff v,ofReal_integral_eq_lintegral_ofReal h
    (Eventually.of_forall p)]
  let B (j : ℕ) (x : X) := ENNReal.ofReal (b j x)
  have r := lintegral_liminf_le' (μ:=μ) (f:=B) (fun j => (k j).aemeasurable.ennreal_ofReal)
  refine le_trans ?_ (r.trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [l,e] with x l' e'
    rw [← (ENNReal.tendsto_ofReal l').liminf_eq]
    exact liminf_le_liminf (e'.mono fun _ q => ENNReal.ofReal_le_ofReal q)
  · refine liminf_le_of_le (by isBoundedDefault) fun y hy => ?_
    obtain ⟨j,hj⟩ := hy.exists
    refine hj.trans ?_
    unfold B
    rw [← ofReal_integral_eq_lintegral_ofReal (k j) (Eventually.of_forall (n j))]
    exact ENNReal.ofReal_le_ofReal (u j)

variable [IsFiniteMeasure μ]

def oscillation (f : X → ℂ) (z : X × X) := ‖f z.1 - f z.2‖^2

theorem osc_int {f : X → ℂ} (h : MemLp f 2 μ) :
    Integrable (oscillation f) (μ.prod μ) := by
  have i := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have k : MemLp (fun z : X × X => f z.1) 2 (μ.prod μ) := by
    refine (memLp_two_iff_integrable_sq_norm
      (h.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mpr ?_
    simpa using i.mul_prod (integrable_const (μ:=μ) (1:ℝ))
  have l := k.comp_measurePreserving Measure.measurePreserving_swap
  exact (memLp_two_iff_integrable_sq_norm (k.sub l).aestronglyMeasurable).mp (k.sub l)

theorem select_constant {f : X → ℂ} {C : ℝ} (h : MemLp f 2 μ) (p : 0 ≤ C)
    (k : ∫ z, oscillation f z ∂μ.prod μ ≤ μ.real univ * C) :
    ∃ c : ℂ, (∫ x, ‖f x-c‖^2 ∂μ) ≤ C := by
  by_cases b : μ = 0
  · exact ⟨0,by simpa [b] using p⟩
  have i := osc_int h
  obtain ⟨y,hy⟩ := exists_le_average b i.integral_prod_right
  rw [average_eq,smul_eq_mul,← integral_prod_symm _ i] at hy
  have m : 0 < μ.real univ :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp b) (measure_ne_top _ _)
  exact ⟨f y,hy.trans ((inv_mul_le_iff₀ m).mpr k)⟩

end Rellich
