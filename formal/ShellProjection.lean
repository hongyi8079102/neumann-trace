import ShellSplit

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Upper Filter Topology Coercive
set_option maxHeartbeats 2100000
variable {d : ℕ}

def shellCoeff (d : ℕ) (j : ℝ) (z : Pair) :=
  Coercive.weight j / d * (shellRate d (Y j)/π)^((d:ℝ)/2) *
    (shellMultiplier d (Y j) z.1 * shellMultiplier d (Y j) z.2)

def remCoeff (d : ℕ) (j : ℝ) (z : Pair) := remWeight j z *
  ((radiusProduct d z)^(((d:ℝ)-2)/2)/d * (shellRate d (Y j)/π)^((d:ℝ)/2))

theorem coeff_cont (hd : 32 < d) (j : ℝ) :
    Continuous (shellCoeff d j) ∧ Continuous (remCoeff d j) := by
  have a := shellMultiplier_cont hd (Y j)
  have b := remWeight_cont j
  have e : 0 ≤ ((d:ℝ)-2)/2 := by linarith [show (32:ℝ) < d by exact_mod_cast hd]
  have r : Continuous (radiusProduct d) := by unfold radiusProduct shellRadius;fun_prop
  exact ⟨continuous_const.mul ((a.comp continuous_fst).mul (a.comp continuous_snd)),
    b.mul ((((continuous_rpow_const e).comp r).div_const _).mul continuous_const)⟩

theorem shellGood_orbit (hd : 32 < d) (j : ℝ) {f : ℝ × Dir d → ℝ} (cf : Continuous f) :
    shellGood j f = ∫ z, shellCoeff d j z * orbit (Y j) f z ∂μ₂ := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let h := fun x : ℝ × Dir d => shellMultiplier d (Y j) x.1 * f x
  let J := fun z : Pair × (Dir d × Dir d) =>
    h (z.1.1,z.2.1) * h (z.1.2,z.2.2) * gaussianDistance (shellRate d (Y j))
      ‖shellPoint (z.1.1,z.2.1)-shellPoint (z.1.2,z.2.2)‖
  have ch : Continuous h := ((shellMultiplier_cont hd _).comp continuous_fst).mul cf
  have cp : Continuous (shellPoint (d:=d)) := by unfold shellPoint shellRadius;fun_prop
  have cj : Continuous J := by unfold J gaussianDistance;fun_prop
  have i : Integrable J (μ₂.prod (angularVol d)) := compact_average
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ)
    (pair_support window_ae (Eventually.of_forall fun _ => trivial)) cj
  unfold shellGood shellMeasure
  dsimp only
  rw [cross_prod_integral μ₁ (surface d)]
  change _ * (∫ z, J z ∂μ₂.prod (angularVol d)) = _
  rw [integral_prod _ i,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [orbit,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [J,h,shellCoeff,shellPair,shellPoint]
  ring

theorem orbit_add [NeZero d] {w : Pair → ℝ} (cw : Continuous w)
    {f : ℝ × Dir d → ℝ} (cf : Continuous f) (y : ℝ) :
    (∫ z, w z * orbit y f z ∂μ₂) =
    (∫ z, w z * orbit y (radialPart f) z ∂μ₂) +
      ∫ z, w z * orbit y (f-radialPart f) z ∂μ₂ := by
  have cp := radialPart_cont cf
  have cd : Continuous (f-radialPart f) := cf.sub cp
  rw [← integral_add (kernel_integrable (cw.mul (orbit_cont cp y)))
    (kernel_integrable (cw.mul (orbit_cont cd y)))]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by dsimp only;rw [orbit_split cf,mul_add]

theorem mode_add (hd : 32 < d) {f : ℝ × Dir d → ℝ} (cf : Continuous f) (j : ℝ) :
    shellMode j f = shellMode j (radialPart f) + shellMode j (f-radialPart f) := by
  haveI : NeZero d := ⟨by omega⟩
  have cp := radialPart_cont cf
  have cd : Continuous (f-radialPart f) := cf.sub cp
  have c := coeff_cont hd j
  unfold shellMode
  rw [shellGood_orbit hd j cf,shellGood_orbit hd j cp,shellGood_orbit hd j cd,
    orbit_add c.1 cf]
  have r := orbit_add c.2 cf (Y j)
  change (∫ z, angularTerm j f z ∂μ₂) = (∫ z, angularTerm j (radialPart f) z ∂μ₂)
    + ∫ z, angularTerm j (f-radialPart f) z ∂μ₂ at r
  rw [r]
  ring

theorem mass_split [NeZero d] {f : ℝ × Dir d → ℝ} (cf : Continuous f) :
    massSq (shellSize f) =
      massSq (shellSize (radialPart f)) + massSq (shellSize (f-radialPart f)) := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have cp := radialPart_cont cf
  have cd : Continuous (f-radialPart f) := cf.sub cp
  have i {g : ShellField d} (c : Continuous g) :=
    (memLp_two_iff_integrable_sq (shellSize_mem c).1).mp (shellSize_mem c)
  unfold massSq
  rw [← integral_add (i cp) (i cd)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [shellSize,sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  let a := (∫ v, f (s,v) ∂surface d)/(surface d).real univ
  have l : Continuous (fun u => f (s,u)) := cf.comp (continuous_const.prodMk continuous_id)
  have w : (∫ u, f (s,u) ∂surface d) = (surface d).real univ * a :=
    (mul_div_cancel₀ _ (area_pos d).ne').symm
  change _ = (∫ _ : Dir d, a^2 ∂surface d) + ∫ u, (f (s,u)-a)^2 ∂surface d
  simp_rw [sub_sq]
  rw [integral_add (show Integrable (fun u => f (s,u)^2 - 2 * f (s,u) * a) (surface d) from ((compact_int (l.pow 2)).sub (((compact_int l).const_mul 2).mul_const a)))
    (integrable_const (a^2)),integral_sub (compact_int (l.pow 2)) (((compact_int l).const_mul 2).mul_const a),
    integral_mul_const,integral_const_mul,w,integral_const,smul_eq_mul]
  ring

theorem angular_projection :
    ∀ᶠ d : ℕ in atTop, ∀ f : ℝ × Dir d → ℝ, Continuous f →
      shellEnergy (radialPart f) + 3/10 * massSq (shellSize (f-radialPart f)) ≤ shellEnergy f := by
  filter_upwards [eventually_gt_atTop 32,shellCoercive] with d hd h
  haveI : NeZero d := ⟨by omega⟩
  intro f cf
  have g := h (f-radialPart f) (cf.sub (radialPart_cont cf))
  unfold shellEnergy at g ⊢
  rw [mass_split cf,mode_add hd cf 1,mode_add hd cf 2,mode_add hd cf 3]
  linarith only [g]

end PlaneWave
