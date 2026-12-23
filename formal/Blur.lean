import HalfChord
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory ContinuousLinearMap Set Filter
open scoped Convolution ContDiff
set_option maxHeartbeats 1600000
variable {d : ℕ} {V : Set (E d)} (φ : ContDiffBump (0 : E d)) (u : State V)

def extend := V.indicator (⇑u)
def blur := φ.normed volume ⋆[lsmul ℝ ℝ, volume] extend u
def density := φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun z => ‖extend u z‖^2)

theorem extend_int (h : Bornology.IsBounded V) (m : MeasurableSet V) :
    Integrable (extend u) := by
  haveI : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  exact (integrable_indicator_iff m).mpr ((Lp.memLp u).integrable (by norm_num))

theorem square_int (m : MeasurableSet V) : Integrable (fun z => ‖extend u z‖^2) := by
  have k : MemLp (extend u) 2 volume := (memLp_indicator_iff_restrict m).mpr (Lp.memLp u)
  exact (memLp_two_iff_integrable_sq_norm k.aestronglyMeasurable).mp k

theorem density_int (m : MeasurableSet V) : Integrable (density φ u) :=
  φ.integrable_normed.integrable_convolution _ (square_int u m)

theorem density_cont (m : MeasurableSet V) : Continuous (density φ u) :=
  φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
    (square_int u m).locallyIntegrable

theorem density_mass (m : MeasurableSet V) : ∫ z, density φ u z = ‖u‖^2 := by
  rw [density,integral_convolution _ φ.integrable_normed (square_int u m),
    φ.integral_normed,lsmul_apply,one_smul,state_norm u (Filter.EventuallyEq.refl _ _),
    ← integral_indicator m]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ V <;> simp [extend,hz]

theorem blur_smooth (h : Bornology.IsBounded V) (m : MeasurableSet V) :
    ContDiff ℝ 1 (blur φ u) := by
  exact φ.hasCompactSupport_normed.contDiff_convolution_left (n:=1) _
    φ.contDiff_normed (extend_int u h m).locallyIntegrable

theorem blur_estimate (h : Bornology.IsBounded V) (m : MeasurableSet V) (x : E d) :
    ‖blur φ u x‖^2 ≤ density φ u x := by
  rw [blur,density,convolution_eq_swap,convolution_eq_swap]
  refine moment (f:=extend u) (w:=fun t => φ.normed volume (x-t))
    (φ.integrable_normed.comp_sub_left x) (fun t => φ.nonneg_normed _) ?_ ?_ ?_
  · rw [integral_sub_left_eq_self,φ.integral_normed]
  · exact convolutionExistsAt_iff_integrable_swap.mp
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
        (extend_int u h m).locallyIntegrable x)
  · exact convolutionExistsAt_iff_integrable_swap.mp
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
        (square_int u m).locallyIntegrable x)

end Rellich
