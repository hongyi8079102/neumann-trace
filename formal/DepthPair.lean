import BallDepth
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Filter Topology Metric
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem shell_point_cont (d : ℕ) : Continuous (shellPoint (d:=d)) := by
  unfold shellPoint shellRadius;fun_prop

theorem shell_double {H : (ℝ × Dir d) × (ℝ × Dir d) → ℝ} (c : Continuous H) :
    Integrable H ((shellMeasure d).prod (shellMeasure d)) := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have k : IsCompact (Upper.window ×ˢ (univ : Set (Dir d))) := isCompact_Icc.prod isCompact_univ
  have a : ∀ᵐ z ∂shellMeasure d, z ∈ Upper.window ×ˢ (univ : Set (Dir d)) :=
    pair_support (ae_restrict_mem measurableSet_Icc) (Eventually.of_forall fun _ => trivial)
  exact compact_average (k.prod k) (pair_support a a) c

theorem cut_pair (hd : 32 < d) {F : EP d → ℝ} (c : Continuous F) (p : ∀ z, 0 ≤ F z) :
    (∫ z, depthJac d z.1.1 * depthJac d z.2.1 *
      F (shellPoint z.1,shellPoint z.2) ∂(shellMeasure d).prod (shellMeasure d)) ≤
      ∫ z, F z ∂(freqVol d).prod (freqVol d) := by
  haveI := freq_finite d
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have j := jac_cont hd
  have cp := shell_point_cont d
  let G := fun x => ∫ u, depthJac d u.1 * F (x,shellPoint u) ∂shellMeasure d
  have cg : Continuous G := by
    have e : shellMeasure d = (volume.prod (surface d)).restrict
        (Upper.window ×ˢ (univ : Set (Dir d))) := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    unfold G
    simp_rw [e]
    apply continuous_parametric_integral_of_continuous _ (isCompact_Icc.prod isCompact_univ)
    unfold Function.uncurry;fun_prop
  have gp (x) : 0 ≤ G x :=
    integral_nonneg fun _ => mul_nonneg (by unfold depthJac;positivity) (p _)
  have w := shell_cut hd cg gp
  rw [integral_prod _ (shell_double (by fun_prop)),integral_prod _ (pair_int c)]
  apply le_trans _ ((integral_mono (freq_int cg) (pair_int c).integral_prod_left
    (show ∀ x, G x ≤ ∫ y, F (x,y) ∂freqVol d from fun x =>
      shell_cut hd (c.comp (continuous_const.prodMk continuous_id)) fun _ => p _)))
  refine le_trans (le_of_eq ?_) w
  simp only [G,← integral_const_mul,mul_assoc]

end PlaneWave
