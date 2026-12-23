import ShellKernel
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Upper Filter Topology Coercive
set_option maxHeartbeats 1800000

abbrev ShellField (d : ℕ) := ℝ × Dir d → ℝ

def remWeight (j : ℝ) (z : Pair) :=
  Coercive.weight j * ((floorS z.1-floorS z.2)^2/(4*floorS z.1*floorS z.2))

def shellSize {d : ℕ} (f : ShellField d) (s : ℝ) :=
  √(∫ u, f (s,u)^2 ∂surface d)

def angularTerm {d : ℕ} (j : ℝ) (f : ShellField d) (z : Pair) :=
  remWeight j z * ((radiusProduct d z)^(((d:ℝ)-2)/2)/d * (shellRate d (Y j)/π)^((d:ℝ)/2)) *
    ∫ u, shellPair (shellRadius d z.1) (shellRadius d z.2)
      (gaussianDistance (shellRate d (Y j))) u * (f (z.1,u.1) * f (z.2,u.2))
      ∂(surface d).prod (surface d)

theorem remWeight_cont (j : ℝ) : Continuous (remWeight j) := by
  unfold remWeight floorS
  fun_prop (disch := intros; exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<4)
    (floor_pos _)) (floor_pos _)).ne')

theorem shellSize_mem {d : ℕ} {f : ShellField d} (c : Continuous f) :
    MemLp (shellSize f) 2 μ₁ := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have i : Integrable (fun z => f z ^ 2) (μ₁.prod (surface d)) :=
    compact_average (isCompact_Icc.prod isCompact_univ)
      (pair_support (ae_restrict_mem measurableSet_Icc) (Eventually.of_forall fun _ => trivial))
      (c.pow 2)
  have a := i.integral_prod_left
  refine (memLp_two_iff_integrable_sq (continuous_sqrt.comp_aestronglyMeasurable a.1)).mpr ?_
  simp only [sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact a

theorem angular_point {d : ℕ} {f : ShellField d} (c : Continuous f)
    (p : Dir d) (j : ℝ) (z : Pair) :
    |angularTerm j f z| ≤ remWeight j z * shellKernel d (Y j) p z *
      (shellSize f z.1 * shellSize f z.2) := by
  have a : 0 ≤ remWeight j z := by unfold remWeight Coercive.weight floorS;positivity
  have b : 0 ≤ radiusProduct d z := by unfold radiusProduct shellRadius;positivity
  have t : 0 ≤ shellRate d (Y j) := by unfold shellRate Y;positivity
  have g : Continuous (gaussianDistance (shellRate d (Y j))) := by unfold gaussianDistance;fun_prop
  have u (s : ℝ) : Continuous (fun v => f (s,v)) := c.comp (continuous_const.prodMk continuous_id)
  unfold angularTerm shellKernel shellSize
  rw [abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (shell_schur g (fun _ => (exp_pos _).le)
    _ _ p (u z.1) (u z.2)) (by positivity)).trans_eq ?_
  ring

theorem rem_upper {j : ℝ} (hj : 0 < j) {g : ℝ → ℝ} (h : MemLp g 2 μ₁) :
    form (fun z => remWeight j z * G (Y j) z) g g ≤ loss j * massSq g := by
  have p : 0 < Y j := by unfold Y; positivity
  have w : 0 ≤ Coercive.weight j := by unfold Coercive.weight; positivity
  have a := form_lower (k:=fun z => -remK (Y j) z) (rem_cont _).neg h
    (by simpa only [neg_sq] using rem_hs p :
      (∫ z, (-remK (Y j) z)^2 ∂μ₂) ≤ √(Y j)*exp (-(Y j))/(16*√π*(3/20)))
  simp only [form,neg_mul,integral_neg,neg_le_neg_iff] at a
  have e : (fun z => remWeight j z * G (Y j) z) =
      (fun z => Coercive.weight j * remK (Y j) z) := by
    funext z;unfold remWeight remK;ring
  rw [e,form_scale,loss,mul_assoc]
  exact mul_le_mul_of_nonneg_left a w

theorem angular_loss {j ε : ℝ} (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ f : ShellField d, Continuous f →
      |∫ z, angularTerm j f z ∂μ₂| ≤ (loss j + ε) * massSq (shellSize f) := by
  have hy : 0 < Y j := by unfold Y; positivity
  let k := fun z => remWeight j z * G (Y j) z
  have ck : Continuous k := (remWeight_cont j).mul (by unfold G;fun_prop)
  filter_upwards [eventually_gt_atTop 32,Metric.tendstoUniformlyOn_iff.mp
    (radial_uniform (remWeight_cont j) hy) (ε/16) (by positivity)] with d hd u
  intro f c
  haveI : NeZero d := ⟨by omega⟩
  let p : Dir d := ⟨EuclideanSpace.single 0 1, by simp⟩
  let g := shellSize f
  have h := shellSize_mem c
  have i := h.integrable (by norm_num)
  have v := form_integrable ck i i
  have w := (i.mul_prod i).const_mul (ε/16)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (v.add w) ?_).trans ?_
  · filter_upwards [window_ae] with z hz
    rw [Real.norm_eq_abs]
    apply (angular_point c p j z).trans
    have a : shellKernel d (Y j) p z = radialG d (Y j) z := by
      cases d with
      | zero => omega
      | succ m => exact shell_exact hd hy p hz
    have t := u z hz
    rw [Real.dist_eq,abs_lt] at t
    change _ ≤ k z * (g z.1 * g z.2) + ε/16 * (g z.1 * g z.2)
    rw [a,← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold k;linarith) (by unfold shellSize;positivity)
  · have a := rem_upper hj h
    have b := window_l1 h
    have t : (∫ s, g s ∂μ₁) ≤ 4 * √(massSq g) := by
      have v (s) : ‖shellSize f s‖ = shellSize f s := (Real.norm_eq_abs _).trans (abs_of_nonneg (sqrt_nonneg _))
      simpa only [v] using b
    have q : 0 ≤ ∫ s, g s ∂μ₁ := integral_nonneg fun _ => sqrt_nonneg _
    have r := mul_le_mul t t q (by positivity)
    have m : 0 ≤ massSq g := integral_nonneg fun _ => sq_nonneg _
    rw [mul_mul_mul_comm (4:ℝ) _ 4 _,Real.mul_self_sqrt m] at r
    simp only [Pi.add_apply]
    rw [integral_add v w,integral_const_mul,integral_prod_mul (shellSize f) (shellSize f)]
    change form k g g + ε/16 * ((∫ s, g s ∂μ₁)*(∫ s, g s ∂μ₁)) ≤ _
    change form k g g ≤ loss j * massSq g at a
    change _ ≤ _ * massSq g
    linarith only [a,mul_le_mul_of_nonneg_left r he.le]

end PlaneWave
