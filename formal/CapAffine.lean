import CapPolynomial
import ScalarChecks
noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 3000000

/-- The two choices of initial data produce the coefficients A and B. -/
def capLine (d : ℕ) (h : ℝ) (a : Bool) : ℕ → ℝ
  | 0 => if a then 1 else 0
  | 1 => if a then -(d*h^2) else d*h/((d-1:ℕ):ℝ)
  | j+2 =>
    let y := d*h^2
    y*((j+1:ℝ)*(d-y)*capLine d h a j -
      (((d-1:ℕ):ℝ)+2*(j+1:ℝ))*capLine d h a (j+1))/(((d-1:ℕ):ℝ)+(j+1:ℝ))

def volLine (d : ℕ) (h : ℝ) (a : Bool) : ℕ → ℝ
  | 0 => ((d-d*h^2)*capLine d h a 0 - capLine d h a 1)/d
  | j+1 => ((d-d*h^2)*(capLine d h a (j+1)+(j+1:ℝ)*volLine d h a j) -
      capLine d h a (j+2))/(d+2*(j+1:ℝ))

def lensLine (d : ℕ) (h : ℝ) (a : Bool) :=
  ∑ j ∈ Finset.range (2*d+55), coeffExp (2*decay d) j *
    ((offset d+d*h^2)^2 * volLine d h a j + 2*(offset d+d*h^2)*volLine d h a (j+1) +
      volLine d h a (j+2))

def capScale (d : ℕ) (h : ℝ) := (√(1-h^2))^(d-1) / sineCap 0 (d-2)

variable {d : ℕ} {h p : ℝ}
theorem cap_linearity (hd : 2 ≤ d) (lo : 0 ≤ h)
    (e : sineCap h (d-2) = (√(1-h^2))^(d-1)*p) (j : ℕ) :
    boundaryValue d (d*h^2) j = capScale d h * (capLine d h true j*p + capLine d h false j) := by
  have dp : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have z : boundaryValue d (d*h^2) 0 = capScale d h * p := by
    rw [boundaryValue,mul_div_cancel_left₀ _ dp,sqrt_sq lo,e,capScale]
    ring
  induction j using Nat.twoStepInduction with
  | zero => simpa [capLine] using z
  | one =>
    rw [boundaryValue,z,mul_div_cancel_left₀ _ dp,Real.sqrt_mul (by positivity),sqrt_sq lo]
    have b : √(d:ℝ) * √(d:ℝ) = d := Real.mul_self_sqrt (by positivity)
    simp only [capLine,capScale,ite_true,Bool.false_eq_true,ite_false,div_eq_mul_inv,mul_inv]
    linear_combination h * (↑(d-1:ℕ):ℝ)⁻¹ * (sineCap 0 (d-2))⁻¹ * (√(1-h^2))^(d-1) * b
  | more j i k =>
    rw [boundaryValue,i,k,capLine,capLine]
    ring

theorem volume_linearity (hd : 2 ≤ d) (lo : 0 ≤ h)
    (e : sineCap h (d-2) = (√(1-h^2))^(d-1)*p) (j : ℕ) :
    momentValue d (d*h^2) j = capScale d h * (volLine d h true j*p + volLine d h false j) := by
  induction j with
  | zero =>
    rw [momentValue,cap_linearity hd lo e,cap_linearity hd lo e,volLine,volLine]
    ring
  | succ j ih =>
    rw [momentValue,ih,cap_linearity hd lo e,cap_linearity hd lo e,volLine,volLine]
    ring

theorem scalar_linearity (hd : 2 ≤ d) (lo : 0 ≤ h)
    (e : sineCap h (d-2) = (√(1-h^2))^(d-1)*p) :
    scalarSum d (d*h^2) = capScale d h * (lensLine d h true*p + lensLine d h false) := by
  unfold scalarSum lensLine
  rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [volume_linearity hd lo e]
  ring

theorem scalar_approx (hd : 2 ≤ d) (lo : 0 ≤ h) (hi : h ≤ 1)
    (N : ℕ) (small : capFactor (d-2) N < 1) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ capPoly (d-2) N 0 * capFactor (d-2) N / (1-capFactor (d-2) N) ∧
      scalarSum d (d*h^2) = capScale d h *
        (lensLine d h true*(capPoly (d-2) N h+e) + lensLine d h false) := by
  obtain ⟨e,a,b,c⟩ := cap_polynomial_bound _ _ lo hi small
  rw [show d-2+1 = d-1 by omega] at c
  exact ⟨e,a,b,scalar_linearity hd lo c⟩
end PlaneWave
