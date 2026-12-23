import CapRecurrence
import PositiveSum

/- The finite certificate now tests real scalar expressions only.
Directed rounding and the concrete covers still need proof terms. -/
noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 2300000
variable {d : ℕ}

def scalarSum (d : ℕ) (y : ℝ) :=
  ∑ j ∈ Finset.range (2*d+55), coeffExp (2*decay d) j *
    ((offset d+y)^2 * momentValue d y j + 2*(offset d+y)*momentValue d y (j+1) +
      momentValue d y (j+2))

def endpointValue (d : ℕ) (y : ℝ) :=
  √((1+2*offset d/d)^d) / (lowerSum d (d+35))^2 * scalarSum d y * exp (tau d*y)

def scalarTest (d : ℕ) (l r : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ r ∧ r ≤ d ∧
  endpointValue d l * exp ((tau d+decay d)*(r-l)) *
    (1+(r-l)/(2*(offset d+l)))^2 < 5000/3617 * floorH d l r

def scalarChecks : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d

theorem endpoint_exact [NeZero d] (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y) (hi : y ≤ d) :
    exp (tau d*y) * (upperSum d y (d+27) / ((radius d)^d * (lowerSum d (d+35))^2)) =
      endpointValue d y := by
  have p : 0 < offset d := by unfold offset; split_ifs <;> positivity
  have e : upperSum d y (d+27) = scalarSum d y := by
    unfold upperSum scalarSum
    simp_rw [cap_moment_value hd hy hi,show 2*(d+27)+1 = 2*d+55 by omega]
  have k : (√(1+2*offset d/d))^d = √((1+2*offset d/d)^d) := by
    rw [← Real.sqrt_sq (pow_nonneg (sqrt_nonneg (1+2*offset d/d)) d),
      ← pow_mul,mul_comm d, pow_mul,Real.sq_sqrt (by positivity)]
  rw [endpointValue,e,radius,inv_pow,k,div_eq_mul_inv (scalarSum d y),mul_inv,inv_inv]
  ring

theorem scalar_certificate [NeZero d] (hd : 2 ≤ d) (hi : d ≤ 41)
    (cover : Covered (scalarTest d) 0 d) : finiteCertificate d := by
  refine ⟨lower_positive hd hi,?_⟩
  have lift {l r : ℝ} (c : Covered (scalarTest d) l r) : Covered (finiteTest d) l r := by
    induction c with
    | leaf h =>
      refine Covered.leaf ⟨h.1,h.2.1,?_⟩
      rw [endpoint_exact hd h.1 (h.2.1.trans h.2.2.1)]
      exact h.2.2.2
    | join _ _ a b => exact Covered.join a b
  exact lift cover

theorem lower_bounds_of_scalar_checks (finite : scalarChecks) (high : highChecks) :
    CountingClaim ∧ 3617/5000 ≤ traceConstant :=
  lower_bounds_of_checks (fun d _ hd hi => scalar_certificate hd hi (finite d hd hi)) high
end PlaneWave
