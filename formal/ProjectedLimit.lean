import ShellProjection
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Upper Filter Topology Coercive
set_option maxHeartbeats 2000000
variable {d : ℕ}

def shellProfile (f : ShellField d) (s : ℝ) :=
  √((surface d).real univ) * ((∫ u, f (s,u) ∂surface d)/(surface d).real univ)

def fixedWeight (j : ℝ) (z : Pair) :=
  Coercive.weight j * K (floorS z.1) (floorS z.2) (Y j)

theorem fixed_cont (j : ℝ) : Continuous (fixedWeight j) := by
  unfold fixedWeight K floorS
  fun_prop (disch := intros; exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<4)
    (floor_pos _)) (floor_pos _)).ne')

theorem profile_sq (f : ShellField d) (s : ℝ) :
    shellProfile f s ^ 2 = shellSize (radialPart f) s ^ 2 := by
  unfold shellProfile shellSize
  rw [mul_pow,sq_sqrt measureReal_nonneg,sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp only [radialPart,integral_const,smul_eq_mul]

theorem profile_mem [NeZero d] {f : ℝ × Dir d → ℝ} (cf : Continuous f) :
    MemLp (shellProfile f) 2 μ₁ := by
  let p : Dir d := ⟨EuclideanSpace.single 0 1,by simp⟩
  have h : Continuous (shellProfile f) :=
    continuous_const.mul ((radialPart_cont cf).comp (continuous_id.prodMk (continuous_const (y:=p))))
  have v := shellSize_mem (radialPart_cont cf)
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  simp_rw [profile_sq]
  exact (memLp_two_iff_integrable_sq v.1).mp v

theorem radial_orbit (f : ShellField d) (p : Dir d) (z : Pair) (y : ℝ) :
    orbit y (radialPart f) z =
      (∫ v, shellPair (shellRadius d z.1) (shellRadius d z.2)
        (gaussianDistance (shellRate d y)) (p,v) ∂surface d) *
        (shellProfile f z.1 * shellProfile f z.2) := by
  let a := (surface d).real univ
  let q := fun s => (∫ u, f (s,u) ∂surface d)/a
  let F := gaussianDistance (shellRate d y)
  let r := shellRadius d z.1
  let t := shellRadius d z.2
  have c : Continuous F := by unfold F gaussianDistance; fun_prop
  have h := shell_marginal c r t p (continuous_const (y:=q z.1*q z.2))
  rw [integral_const,smul_eq_mul] at h
  change (∫ u, shellPair r t F u * (q z.1*q z.2) ∂angularVol d) = _
  rw [h]
  unfold shellProfile
  rw [mul_mul_mul_comm (√a) _ (√a),mul_self_sqrt (show 0 ≤ a from measureReal_nonneg)]

theorem mode_profile (hd : 32 < d) {f : ℝ × Dir d → ℝ} (cf : Continuous f)
    (p : Dir d) (j : ℝ) :
    shellMode j (radialPart f) =
      form (fun z => fixedWeight j z * shellKernel d (Y j) p z) (shellProfile f) (shellProfile f) := by
  have c := radialPart_cont cf
  have h := orbit_cont c (Y j)
  have k := coeff_cont hd j
  rw [shellMode,shellGood_orbit hd j c]
  change _ + (∫ z, remCoeff d j z * orbit (Y j) (radialPart f) z ∂μ₂) = _
  rw [← integral_add (kernel_integrable (k.1.mul h)) (kernel_integrable (k.2.mul h))]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [radial_orbit f p]
  unfold fixedWeight shellCoeff shellMultiplier remCoeff remWeight shellKernel radiusProduct
  rw [decomp (floor_pos _) (floor_pos _),mul_rpow (show 0 ≤ shellRadius d z.1 from sqrt_nonneg _)
    (show 0 ≤ shellRadius d z.2 from sqrt_nonneg _)]
  ring

theorem mode_convergence {j ε : ℝ} (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ f : ℝ × Dir d → ℝ, Continuous f →
      |shellMode j (radialPart f) - form (mode j) (shellProfile f) (shellProfile f)| ≤
        ε * massSq (shellProfile f) := by
  filter_upwards [eventually_gt_atTop 32,
    shell_operator_limit (fixed_cont j) (show 0 < Y j by unfold Y; positivity) he] with d hd h
  haveI : NeZero d := ⟨by omega⟩
  let p : Dir d := ⟨EuclideanSpace.single 0 1,by simp⟩
  intro f c
  have a := profile_mem c
  have b := h p _ _ a a
  have e : (fun z => fixedWeight j z * G (Y j) z) = mode j := by
    funext z;unfold fixedWeight mode;ring
  have m : 0 ≤ massSq (shellProfile f) := integral_nonneg fun _ => sq_nonneg _
  rw [e,mul_self_sqrt m] at b
  rw [mode_profile hd c p]
  exact b

theorem shell_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ f : ℝ × Dir d → ℝ, Continuous f →
      12/25 * massSq (shellProfile f) + form limitK (shellProfile f) (shellProfile f) +
        3/10 * massSq (shellSize (f-radialPart f)) ≤ shellEnergy f + ε * massSq (shellProfile f) := by
  have a : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 32,angular_projection,mode_convergence (j:=1) (by norm_num) a,
    mode_convergence (j:=2) (by norm_num) a,mode_convergence (j:=3) (by norm_num) a] with d hd h u v w
  haveI : NeZero d := ⟨by omega⟩
  intro f c
  have i := (profile_mem c).integrable (by norm_num)
  have b := h f c
  have m : massSq (shellSize (radialPart f)) = massSq (shellProfile f) := by
    simp only [massSq,profile_sq]
  unfold shellEnergy at b ⊢
  rw [m] at b
  rw [limitK,form_add (k:=mode 1 + mode 2) ((Upper.mode_cont 1).add (Upper.mode_cont 2)) (Upper.mode_cont 3) i,
    form_add (Upper.mode_cont 1) (Upper.mode_cont 2) i]
  linarith only [b,(abs_le.mp (u f c)).1,(abs_le.mp (v f c)).1,(abs_le.mp (w f c)).1]

end PlaneWave
