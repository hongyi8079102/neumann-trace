import AngularLoss
import GaussianPositive
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Upper Filter Topology Coercive
set_option maxHeartbeats 1400000

abbrev shellMeasure (d : ℕ) := μ₁.prod (surface d)

def shellPoint {d : ℕ} (x : ℝ × Dir d) := shellRadius d x.1 • (x.2:E d)

def shellMultiplier (d : ℕ) (y s : ℝ) :=
  (shellRadius d s)^(((d:ℝ)-2)/2) * (1+y/floorS s)

def shellGood {d : ℕ} (j : ℝ) (f : ShellField d) :=
  let h := fun x : ℝ × Dir d => shellMultiplier d (Y j) x.1 * f x
  Coercive.weight j / d * (shellRate d (Y j)/π)^((d:ℝ)/2) *
    ∫ z, h z.1 * h z.2 * gaussianDistance (shellRate d (Y j))
      ‖shellPoint z.1-shellPoint z.2‖ ∂(shellMeasure d).prod (shellMeasure d)

def shellMode {d : ℕ} (j : ℝ) (f : ShellField d) :=
  shellGood j f + ∫ z, angularTerm j f z ∂μ₂

def shellEnergy {d : ℕ} (f : ShellField d) :=
  12/25 * massSq (shellSize f) + (shellMode 1 f + shellMode 2 f + shellMode 3 f)

theorem shell_int {d : ℕ} {f : ShellField d} (c : Continuous f) : Integrable f (shellMeasure d) := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact compact_average (isCompact_Icc.prod isCompact_univ)
    (pair_support (ae_restrict_mem measurableSet_Icc) (Eventually.of_forall fun _ => trivial)) c

theorem shellMultiplier_cont {d : ℕ} (hd : 32 < d) (y : ℝ) :
    Continuous (shellMultiplier d y) := by
  have a : 0 ≤ ((d:ℝ)-2)/2 := by linarith [show (32:ℝ) < d by exact_mod_cast hd]
  have r : Continuous (shellRadius d) := by unfold shellRadius;fun_prop
  have s : Continuous (fun x => 1+y/floorS x) := by
    unfold floorS;fun_prop (disch := intros; exact (floor_pos _).ne')
  exact ((continuous_rpow_const a).comp r).mul s

theorem shellGood_pos {d : ℕ} (hd : 32 < d) {j : ℝ} (hj : 0 < j) {f : ShellField d}
    (c : Continuous f) : 0 ≤ shellGood j f := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have p : Continuous (shellPoint (d:=d)) := by unfold shellPoint shellRadius;fun_prop
  have h : Continuous (fun x : ℝ × Dir d => shellMultiplier d (Y j) x.1 * f x) :=
    ((shellMultiplier_cont hd (Y j)).comp continuous_fst).mul c
  have a : 0 < shellRate d (Y j) := by unfold shellRate Y;positivity
  exact mul_nonneg (by unfold Coercive.weight;positivity) (gaussian_positive p h (shell_int h) a)

/-- Uniform in the signed field, without any symmetry assumption on it. -/
theorem shellCoercive :
    ∀ᶠ d : ℕ in atTop, ∀ f : ShellField d, Continuous f →
      3/10 * massSq (shellSize f) ≤ shellEnergy f := by
  have a : (0:ℝ) < 1/100 := by norm_num
  filter_upwards [eventually_gt_atTop 32,angular_loss (j:=1) (by norm_num) a,
    angular_loss (j:=2) (by norm_num) a,angular_loss (j:=3) (by norm_num) a] with d hd h i k
  intro f c
  have p : 0 ≤ massSq (shellSize f) := integral_nonneg fun _ => sq_nonneg _
  unfold shellEnergy shellMode
  linarith only [mul_le_mul_of_nonneg_right three_modes.le p, (abs_le.mp (h f c)).1,
    (abs_le.mp (i f c)).1, (abs_le.mp (k f c)).1, shellGood_pos hd (j:=1) (by norm_num) c,
    shellGood_pos hd (j:=2) (by norm_num) c,shellGood_pos hd (j:=3) (by norm_num) c]

end PlaneWave
