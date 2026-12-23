import BallDepth
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Filter Topology Metric
set_option maxHeartbeats 1700000
variable {d : ℕ}

def depthField (g : E d → ℝ) (z : ℝ × Dir d) :=
  √(ballVol d / d) * depthRoot d z.1 * g (shellPoint z)

theorem field_cont (hd : 32 < d) {g : E d → ℝ} (c : Continuous g) :
    Continuous (depthField g) := by
  have h := root_cont hd
  unfold depthField shellPoint shellRadius
  fun_prop

theorem field_pos {g : E d → ℝ} (p : ∀ x, 0 ≤ g x) (z) : 0 ≤ depthField g z :=
  mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg (le_max_right _ _) _)) (p _)

theorem field_scale [NeZero d] :
    √((surface d).real univ) * √(ballVol d / d) / (surface d).real univ = 1/(d:ℝ) := by
  have a := ball_positive d
  have b := dim_pos d
  have w : (surface d).real univ = (d:ℝ)*ballVol d := by
    rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin];rfl
  rw [w,← sqrt_mul (by positivity),show (d:ℝ)*ballVol d * (ballVol d/d) = ballVol d^2 by
    field_simp;ring,sqrt_sq a.le]
  field_simp;ring

theorem field_mass (hd : 32 < d) {g : E d → ℝ} (c : Continuous g) :
    (∫ s, depthRoot d s * shellProfile (depthField g) s ∂halfLine) = ∫ x, g x ∂freqVol d := by
  haveI : NeZero d := ⟨by omega⟩
  rw [ball_depth hd c]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  simp only [shellProfile,depthField,integral_const_mul,depthJac]
  linear_combination (depthRoot d s)^2 * (∫ u, g (shellPoint (s,u)) ∂surface d) * field_scale (d:=d)

theorem field_norm (hd : 32 < d) {g : E d → ℝ} (c : Continuous g) :
    (∫ s, shellSize (depthField g) s ^ 2 ∂halfLine) = ballVol d * ∫ x, g x ^ 2 ∂freqVol d := by
  have a : 0 ≤ ballVol d := measureReal_nonneg
  rw [ball_depth hd (c.pow 2),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  simp only [shellSize,sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp only [depthField,mul_pow,
    sq_sqrt (by positivity : 0 ≤ ballVol d / d),integral_const_mul,depthJac]
  ring

theorem field_mem (hd : 32 < d) {g : E d → ℝ} (c : Continuous g) :
    MemLp (shellSize (depthField g)) 2 halfLine := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have w : Continuous (shellSize (depthField g)) := by
    apply Continuous.sqrt
    simp_rw [← setIntegral_univ (μ:=surface d)]
    apply continuous_parametric_integral_of_continuous _ isCompact_univ
    exact (field_cont hd c).pow 2
  apply (memLp_two_iff_integrable_sq w.aestronglyMeasurable).mpr
  have p : (0:ℝ) ≤ d/2 := by positivity
  unfold halfLine
  rw [← Icc_union_Ioi_eq_Ici p]
  apply IntegrableOn.union (w.pow 2).integrableOn_Icc
  refine (integrable_zero _ _ _).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simp [shellSize,depthField,root_tail hd (mem_Ioi.mp hs).le]

end PlaneWave
