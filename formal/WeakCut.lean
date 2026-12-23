import Weak
noncomputable section
namespace Mosaic
open PlaneWave MeasureTheory Set Filter
open scoped ContDiff
set_option maxHeartbeats 1750000
variable {d : ℕ} {U V D : Set (E d)}

def energyBall (U : Set (E d)) (M : ℝ) : Set (State U) :=
  {u | ∃ g, WeakGradient U u g ∧ ‖u‖^2 + dirichlet g ≤ M}

def part (h : V ⊆ U) (u : State U) : State V :=
  ((Lp.memLp u).mono_measure (Measure.restrict_mono h le_rfl)).toLp _

theorem part_ae (h : V ⊆ U) (u : State U) : part h u =ᵐ[volume.restrict V] u :=
  MemLp.coeFn_toLp _

theorem part_norm (h : V ⊆ U) (u : State U) : ‖part h u‖^2 ≤ ‖u‖^2 := by
  rw [state_norm _ (part_ae h u),state_norm u (EventuallyEq.refl _ _)]
  exact setIntegral_mono_set (memLp_two_iff_integrable_sq_norm
    (Lp.memLp u).aestronglyMeasurable |>.mp (Lp.memLp u))
    (Eventually.of_forall fun _ => sq_nonneg _) h.eventuallyLE

theorem part_weak (h : V ⊆ U) {u : State U} {g : Fin d → State U}
    (a : WeakGradient U u g) : WeakGradient V (part h u) (fun j => part h (g j)) := by
  intro φ hφ hc hs j
  have p := a φ hφ hc (hs.trans h) j
  have x (z) (hz : z ∉ V) : u z * partialD φ z j = 0 := by
    rw [partial_eq hφ,fderiv_of_notMem_tsupport ℝ (mt (@hs z) hz)]
    simp
  have y (z) (hz : z ∉ V) : g j z * φ z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs z) hz),mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => x z (mt (@h z) hz)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => y z (mt (@h z) hz))] at p
  have l : (∫ z in V, part h u z * partialD φ z j) = ∫ z in V, u z * partialD φ z j := by
    apply integral_congr_ae
    filter_upwards [part_ae h u] with z e
    rw [e]
  have r : (∫ z in V, part h (g j) z * φ z) = ∫ z in V, g j z * φ z := by
    apply integral_congr_ae
    filter_upwards [part_ae h (g j)] with z e
    rw [e]
  rw [l,r,setIntegral_eq_integral_of_forall_compl_eq_zero x,
    setIntegral_eq_integral_of_forall_compl_eq_zero y,p]

theorem part_ball (h : V ⊆ U) {M : ℝ} {u : State U} (a : u ∈ energyBall U M) :
    part h u ∈ energyBall V M := by
  obtain ⟨g,b,c⟩ := a
  exact ⟨_,part_weak h b,(add_le_add (part_norm h u)
    (Finset.sum_le_sum (s:=Finset.univ) fun j _ => part_norm h (g j))).trans c⟩

end Mosaic
