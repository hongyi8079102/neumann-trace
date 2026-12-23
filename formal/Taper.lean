import ModelCalculus

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000


open scoped Topology
def taper (Q : Set (E d)) (F : E d → ℝ) (x : E d) := covariogram Q x * F x

theorem taper_int {Q : Set (E d)} {R : ℝ} (a : Admissible Q) (s : fits Q R)
    {F : E d → ℝ} (i : Integrable F) : Integrable (taper Q F) := by
  refine i.mono ((cov_int a s).1.mul i.1) (Eventually.of_forall fun x => ?_)
  rw [taper,norm_mul,Real.norm_eq_abs (covariogram Q x),abs_of_nonneg (cov_range a x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (cov_range a x).2

theorem taper_limit {Q : ℕ → Set (E d)} {R : ℕ → ℝ}
    (a : ∀ n, Admissible (Q n)) (s : ∀ n, fits (Q n) (R n))
    (h : ∀ x, Tendsto (fun n => covariogram (Q n) x) atTop (𝓝 1))
    {F : E d → ℝ} (i : Integrable F) :
    Tendsto (fun n => ∫ x, |taper (Q n) F x - F x|) atTop (𝓝 0) := by
  have z : (0:ℝ) = ∫ _x : E d, (0:ℝ) := by simp
  rw [z]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun n => ((taper_int (a n) (s n) i).sub i).abs.1) i.norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simp only [taper,← sub_one_mul,Real.norm_eq_abs,abs_abs,abs_mul]
    obtain ⟨l,u⟩ := cov_range (a n) x
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · simpa only [one_mul,sub_self,abs_zero] using
      (((h x).mul_const (F x)).sub_const (F x)).abs

end PlaneWave
