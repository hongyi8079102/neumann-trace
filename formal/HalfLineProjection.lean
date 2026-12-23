import ProjectedLimit
import RadialMass

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Upper Filter Topology
set_option maxHeartbeats 1600000
variable {d : ℕ} [NeZero d] {f : ℝ × Dir d → ℝ}

theorem profile_contraction (c : Continuous f) (s : ℝ) :
    shellProfile f s ^ 2 ≤ shellSize f s ^ 2 := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have a := area_pos d
  have b := compact_cs (surface d) (show Continuous (fun u => f (s,u)) from
    c.comp (continuous_const.prodMk continuous_id)) (continuous_const (y:=(1:ℝ)))
  simp only [mul_one,one_pow,integral_const,smul_eq_mul] at b
  have h := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,mul_pow,sq_sqrt (integral_nonneg fun _ => sq_nonneg _),sq_sqrt a.le] at h
  unfold shellProfile shellSize
  rw [mul_pow,sq_sqrt a.le,div_pow,sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h a.le).trans_eq (by ring)

theorem profile_half (c : Continuous f) (i : MemLp (shellSize f) 2 halfLine) :
    MemLp (shellProfile f) 2 halfLine := by
  let p : Dir d := ⟨EuclideanSpace.single 0 1,by simp⟩
  have h : Continuous (shellProfile f) :=
    continuous_const.mul ((radialPart_cont c).comp (continuous_id.prodMk (continuous_const (y:=p))))
  apply i.mono h.aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact sq_le_sq.mp (profile_contraction c s)

/-- Keep the diagonal term on the whole half-line. -/
def frozenEnergy {d : ℕ} (f : ShellField d) :=
  shellEnergy f + 12/25 * ∫ s in Ioi (16:ℝ), shellSize f s ^ 2

theorem halfLine_projection {B ε : ℝ} (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ f : ℝ × Dir d → ℝ, Continuous f → (∀ z, 0 ≤ f z) →
      MemLp (shellSize f) 2 halfLine → (∫ s, shellSize f s ^ 2 ∂halfLine) ≤ B →
      (∫ s, depthRoot d s * shellProfile f s ∂halfLine) = 1 →
      MemLp (shellProfile f) 2 halfLine ∧ (∀ᵐ s ∂halfLine, 0 ≤ shellProfile f s) ∧
        |1 - totalMass (shellProfile f)| ≤ ε ∧
        totalEnergy (shellProfile f) + 3/10 * massSq (shellSize (f-radialPart f)) ≤
          frozenEnergy f + ε := by
  filter_upwards [eventually_gt_atTop 32,shell_limit (div_pos he hb),
    mass_convergence (B:=B) he] with d hd u v
  haveI : NeZero d := ⟨by omega⟩
  intro f c p i b a
  have h := profile_half c i
  have q := profile_contraction c
  have n := (integral_mono h.integrable_sq i.integrable_sq q).trans b
  refine ⟨h,Eventually.of_forall fun s => mul_nonneg (sqrt_nonneg _)
    (div_nonneg (integral_nonneg fun _ => p _) measureReal_nonneg),v _ h n a,?_⟩
  have sub : volume.restrict (Ioi (16:ℝ)) ≤ halfLine :=
    Measure.restrict_mono (Ioi_subset_Ici (by norm_num)) le_rfl
  have m := (h.mono_measure sub).integrable_sq
  have t := integral_mono m (i.mono_measure sub).integrable_sq q
  have e : (∫ s, shellProfile f s ^ 2 ∂halfLine) = massSq (shellProfile f) +
      ∫ s in Ioi (16:ℝ), shellProfile f s ^ 2 := by
    have w : Disjoint Upper.window (Ioi (16:ℝ)) :=
      disjoint_left.mpr fun _ g k => (not_lt.mpr g.2) k
    unfold halfLine
    rw [← Icc_union_Ioi_eq_Ici (by norm_num : (0:ℝ) ≤ 16),
      setIntegral_union w measurableSet_Ioi (profile_mem c).integrable_sq m]
    rfl
  have r : massSq (shellProfile f) ≤ B := by
    rw [e] at n
    exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans n
  have x := mul_le_mul_of_nonneg_left r (div_pos he hb).le
  rw [div_mul_cancel₀ _ hb.ne'] at x
  unfold frozenEnergy totalEnergy
  rw [e]
  linarith only [u f c,x,t]

end PlaneWave
