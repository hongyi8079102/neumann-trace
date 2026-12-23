import BallPolar
import DepthJac
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Filter Topology Metric
set_option maxHeartbeats 1700000
variable {d : ℕ}

theorem ball_truncated (hd : 32 < d) {F : E d → ℝ} (c : Continuous F) :
    (∫ x, F x ∂freqVol d) =
      ∫ s in Icc (0:ℝ) ((d:ℝ)/2), depthJac d s * (∫ u, F (shellPoint (s,u)) ∂surface d) := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let H := fun r : ℝ => ∫ u, F (r • (u:E d)) ∂surface d
  have a : Continuous H := by
    unfold H
    simp_rw [← setIntegral_univ (μ:=surface d)]
    apply continuous_parametric_integral_of_continuous _ isCompact_univ
    unfold Function.uncurry
    fun_prop
  rw [ball_polar c,depth_subst hd a]
  rfl

theorem ball_depth (hd : 32 < d) {F : E d → ℝ} (c : Continuous F) :
    (∫ x, F x ∂freqVol d) =
      ∫ s, depthJac d s * (∫ u, F (shellPoint (s,u)) ∂surface d) ∂halfLine := by
  rw [ball_truncated hd c]
  let H := fun r : ℝ => ∫ u, F (r • (u:E d)) ∂surface d
  let J := fun s => depthJac d s * H (shellRadius d s)
  have e : (∫ s in Iic ((d:ℝ)/2), J s ∂halfLine) = ∫ s, J s ∂halfLine := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s h
    simp only [mem_Iic,not_le] at h
    simp [J,depthJac,root_tail hd h.le]
  rw [halfLine,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ici_inter_Iic] at e
  exact e

theorem shell_cut (hd : 32 < d) {F : E d → ℝ} (c : Continuous F) (p : ∀ x, 0 ≤ F x) :
    (∫ z, depthJac d z.1 * F (shellPoint z) ∂shellMeasure d) ≤ ∫ x, F x ∂freqVol d := by
  have cp : Continuous (shellPoint (d:=d)) := by unfold shellPoint shellRadius;fun_prop
  have j := jac_cont hd
  have i : Integrable (fun z : ℝ × Dir d => depthJac d z.1 * F (shellPoint z)) (shellMeasure d) :=
    shell_int (by fun_prop)
  rw [integral_prod _ i,ball_truncated hd c]
  simp_rw [integral_const_mul]
  have sub : Upper.window ⊆ Icc (0:ℝ) ((d:ℝ)/2) :=
    Icc_subset_Icc_right (by linarith [show (32:ℝ) < d by exact_mod_cast hd])
  apply integral_mono_measure (Measure.restrict_mono sub le_rfl)
    (Eventually.of_forall fun s => mul_nonneg (by unfold depthJac;positivity) (integral_nonneg fun _ => p _))
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h : Continuous (fun s => ∫ u, F (shellPoint (s,u)) ∂surface d) := by
    simp_rw [← setIntegral_univ (μ:=surface d)]
    apply continuous_parametric_integral_of_continuous _ isCompact_univ
    exact c.comp cp
  exact (j.mul h).integrableOn_Icc

end PlaneWave
