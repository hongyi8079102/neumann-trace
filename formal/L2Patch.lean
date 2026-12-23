import Target
noncomputable section
namespace Mosaic
open PlaneWave MeasureTheory Set Filter
set_option maxHeartbeats 1400000
variable {d : ℕ} {U V D : Set (E d)}

/-- Keep only D and regard the result as an L² function on U. -/
def patch (U : Set (E d)) (m : MeasurableSet D) (h : D ⊆ V) (u : State V) : State U :=
  ((memLp_indicator_iff_restrict m |>.mpr
    ((Lp.memLp u).mono_measure (Measure.restrict_mono h le_rfl))).mono_measure
      Measure.restrict_le_self).toLp _

theorem patch_ae (m : MeasurableSet D) (h : D ⊆ V) (u : State V) :
    patch U m h u =ᵐ[volume.restrict U] D.indicator u :=
  MemLp.coeFn_toLp _

theorem patch_cont (U : Set (E d)) (m : MeasurableSet D) (h : D ⊆ V) :
    Continuous (patch U m h) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have a : ⇑(patch U m h u) - ⇑(patch U m h v) =ᵐ[volume.restrict U]
      D.indicator (⇑u - ⇑v) := by
    filter_upwards [patch_ae (U:=U) m h u,patch_ae (U:=U) m h v] with x e f
    simp only [Pi.sub_apply,e,f]
    by_cases b : x ∈ D <;> simp [b]
  simp only [Lp.dist_def,NNReal.coe_one,one_mul,eLpNorm_congr_ae a]
  apply ENNReal.toReal_mono ((Lp.memLp u).sub (Lp.memLp v)).2.ne
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict m]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

end Mosaic
