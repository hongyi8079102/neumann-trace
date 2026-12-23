import KernelTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Concrete plane waves on Euclidean space. Both measures below are normalized.
The spatial measure may in particular be normalized volume on a measurable set.
All trial spaces are finite sums, with ordinary coordinate derivatives. -/
noncomputable section
namespace PlaneWave
open Matrix MeasureTheory KernelTrace
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder
set_option maxHeartbeats 3500000
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d n r : ℕ}

def wave (p x : E d) : ℂ := Complex.exp ((⟪p,x⟫ : ℂ) * Complex.I)
def partialWave (p x : E d) (j : Fin d) : ℂ := wave p x * ((p j : ℂ)*Complex.I)
def trial (v : Fin n → E d) (c : Fin n → ℂ) (x : E d) : ℂ := ∑ i, c i * wave (v i) x

def partialD (f : E d → ℂ) (x : E d) (j : Fin d) : ℂ :=
  deriv (fun t : ℝ => f (x+t • EuclideanSpace.single j 1)) 0

def energy (μ : Measure (E d)) (f : E d → ℂ) : ℝ :=
  ∫ x, (Complex.normSq (f x) - ∑ j, Complex.normSq (partialD f x j)) ∂μ

def density (p q x : E d) : ℂ :=
  ((1:ℂ) - ↑⟪p,q⟫) * (conj (wave p x) * wave q x)

def kernel (μ : Measure (E d)) (p q : E d) : ℂ := ∫ x, density p q x ∂μ

theorem wave_deriv (p x : E d) (j : Fin d) :
    HasDerivAt (fun t : ℝ => wave p (x+t • EuclideanSpace.single j 1))
      (partialWave p x j) 0 := by
  have h := (((((hasDerivAt_id' (0:ℝ)).mul_const (p j)).const_add ⟪p,x⟫).ofReal_comp).mul_const
    Complex.I).cexp
  simpa [wave, partialWave, inner_add_right,real_inner_smul_right,
    EuclideanSpace.inner_single_right] using h

theorem trial_deriv (v : Fin n → E d) (c : Fin n → ℂ) (x : E d) (j : Fin d) :
    partialD (trial v c) x j = ∑ i, c i * partialWave (v i) x j := by
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (wave_deriv (v i) x j).const_mul (c i))).deriv

theorem density_gradient (p q x : E d) :
    density p q x = conj (wave p x)*wave q x -
      ∑ j, conj (partialWave p x j) * partialWave q x j := by
  have ip : ⟪p,q⟫ = ∑ j, q j*p j := by simp [PiLp.inner_apply, RCLike.inner_apply]
  unfold density
  rw [ip,Complex.ofReal_sum,sub_mul,one_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [partialWave,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul]
  linear_combination (norm := ring) (↑(q i)*↑(p i)*conj (wave p x)*wave q x) * Complex.I_sq

theorem density_bound (p q x : E d) : ‖density p q x‖ ≤ 1+‖p‖*‖q‖ := by
  unfold density
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  simp only [wave,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact (norm_sub_le _ _).trans (by
    rw [norm_one,Complex.norm_real]
    exact add_le_add le_rfl (norm_inner_le_norm _ _))

theorem density_integrable (μ : Measure (E d)) [IsFiniteMeasure μ] (p q : E d) :
    Integrable (density p q) μ := by
  have hc : Continuous (density p q) := by
    unfold density wave
    apply Continuous.mul continuous_const
    apply Continuous.mul
    · apply Complex.continuous_conj.comp
      fun_prop
    · fun_prop
  exact Integrable.of_bound hc.aestronglyMeasurable (1+‖p‖*‖q‖)
    (Filter.Eventually.of_forall (density_bound p q))

theorem kernel_measurable (μ : Measure (E d)) [IsFiniteMeasure μ] :
    Measurable (Function.uncurry (kernel μ)) := by
  let f := fun z : E d × E d => density z.1 z.2
  have h : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry density wave
    apply Continuous.mul
    · fun_prop
    apply Continuous.mul
    · exact Complex.continuous_conj.comp (show Continuous (fun a : (E d × E d) × E d => wave a.1.1 a.2) by unfold wave; fun_prop)
    · fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (ν:=μ)).measurable

theorem kernel_symm (μ : Measure (E d)) (p q : E d) :
    star (kernel μ q p) = kernel μ p q := by
  unfold kernel
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [density,real_inner_comm q p,mul_comm]

theorem kernel_bound (μ : Measure (E d)) [IsProbabilityMeasure μ]
    {p q : E d} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) : ‖kernel μ p q‖ ≤ 2 := by
  have e := norm_integral_le_of_norm_le_const (μ:=μ)
    (Filter.Eventually.of_forall (density_bound p q))
  rw [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at e
  exact e.trans (by nlinarith only [mul_le_mul hp hq (norm_nonneg q) zero_le_one])

theorem diagonal (μ : Measure (E d)) [IsProbabilityMeasure μ] (p : E d) :
    (kernel μ p p).re = 1-‖p‖^2 := by
  have h (x : E d) : density p p x = ((1-‖p‖^2:ℝ):ℂ) := by
    unfold density
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    simp [wave,Complex.norm_exp_ofReal_mul_I]
  unfold kernel
  simp only [h, integral_const,Measure.real,measure_univ,ENNReal.toReal_one,
    one_smul,Complex.ofReal_re]
end PlaneWave
