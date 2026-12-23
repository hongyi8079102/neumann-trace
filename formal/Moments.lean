import Domain
import Envelope

/- The heat moments are integrals of the actual Fourier density. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real SP24
set_option maxHeartbeats 1400000
variable {d : ℕ}

def radial (lam : ℝ) (ξ : E d) := lam * ‖ξ‖^2
def term (lam a : ℝ) (j : ℕ) (ξ : E d) :=
  radial lam ξ ^ j * exp (-a * radial lam ξ)
def moment (Ω : Set (E d)) (lam a : ℝ) (j : ℕ) := ∫ ξ, term lam a j ξ ∂law Ω

theorem term_integrable (Ω : Set (E d)) [IsProbabilityMeasure (law Ω)]
    {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (j : ℕ) :
    Integrable (term lam a j) (law Ω) := by
  apply Integrable.of_bound (by unfold term radial; fun_prop) (j.factorial / a^j : ℝ)
  refine Filter.Eventually.of_forall fun ξ => ?_
  have hy : 0 ≤ radial lam ξ := by unfold radial; positivity
  have h := pow_div_factorial_le_exp _ (mul_nonneg ha.le hy) j
  rw [div_le_iff₀ (by positivity),mul_pow] at h
  unfold term
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),neg_mul,exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [h]

theorem second_pos [NeZero d] (Ω : Set (E d)) [IsProbabilityMeasure (law Ω)]
    {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) :
    0 < moment Ω lam a 2 := by
  have nn (ξ : E d) : 0 ≤ term lam a 2 ξ := by unfold term; positivity
  have ac : law Ω ≪ volume := withDensity_absolutelyContinuous _ _
  have az : ∀ᵐ ξ ∂law Ω, ξ ≠ 0 := by
    rw [ae_iff]
    apply ac
    simp
  have e : Function.support (term lam a 2) =ᵐ[law Ω] Set.univ := by
    filter_upwards [az] with ξ hξ
    have h : 0 < term lam a 2 ξ := by unfold term radial; positivity
    exact propext (iff_of_true h.ne' (Set.mem_univ ξ))
  unfold moment
  rw [integral_pos_iff_support_of_nonneg nn (term_integrable Ω hl ha 2),measure_congr e,
    measure_univ]
  exact zero_lt_one

def heatTest (lam a b : ℝ) (ξ : E d) :=
  term lam a 0 ξ + 16/9*b*term lam a 1 ξ - 8/9*b^2*term lam a 2 ξ

theorem heat_integral (Ω : Set (E d)) [IsProbabilityMeasure (law Ω)]
    {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (b : ℝ) :
    Integrable (heatTest lam a b) (law Ω) ∧
    (∫ ξ, heatTest lam a b ξ ∂law Ω) =
      moment Ω lam a 0 + 16/9*b*moment Ω lam a 1 - 8/9*b^2*moment Ω lam a 2 := by
  have i := term_integrable Ω hl ha
  have j := (i 1).const_mul (16/9*b)
  have k := (i 2).const_mul (8/9*b^2)
  refine ⟨((i 0).add j).sub k, ?_⟩
  unfold heatTest moment
  have s : Integrable (fun ξ => term lam a 0 ξ + 16/9*b*term lam a 1 ξ) (law Ω) := (i 0).add j
  rw [integral_sub s k]
  rw [integral_add (i 0) j, integral_const_mul,integral_const_mul]

theorem envelope_eq {lam τ : ℝ} (hl : 0 < lam) (ht : 0 < τ) (m b δ : ℝ) (ξ : E d) :
    exp (-τ * radial lam ξ) * Envelope.H m b δ τ (radial lam ξ) =
    (1-m)*phi (√(6*τ*radial lam ξ)) + m*heatTest lam (τ+δ) b ξ := by
  have hy : 0 ≤ radial lam ξ := by unfold radial; positivity
  rw [Lower.normalized_phase (Real.sq_sqrt (show 0 ≤ 6*τ*radial lam ξ by positivity))]
  unfold Envelope.H heatTest term
  rw [show -(τ+δ)*radial lam ξ = -τ*radial lam ξ + -δ*radial lam ξ by ring,
      show -4*τ*radial lam ξ = -τ*radial lam ξ + -3*τ*radial lam ξ by ring,
      exp_add,exp_add]
  ring
end PlaneWave
