import GaussMoments

noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

def momentCoef (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 2 => -z/4-3*z^2/4
  | 3 => -z^2/6
  | 4 => z^2/32+3*z^3/16+9*z^4/32
  | 5 => z^3/24+z^4/8
  | 6 => z^4/72
  | _ => 0

def bandQuartic (W : ℕ → ℝ) (z : ℝ) :=
  W 0 - W 2/4*z + (W 4/32-3*W 2/4-W 3/6)*z^2 +
    (3*W 4/16+W 5/24)*z^3+(9*W 4/32+W 5/8+W 6/72)*z^4

theorem quartic_sum (W : ℕ → ℝ) (z : ℝ) :
    ∑ j ∈ Finset.range 7, momentCoef z j * W j = bandQuartic W z := by
  simp [Finset.sum_range_succ,momentCoef,bandQuartic]
  ring

theorem quartic_integral (s z : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let f := fun x : ℝ × ℝ => gaussianTerm s u 0 x * densityPoly z (sectionQ u x.1 x.2)
    Integrable f quadrant ∧ (∫ x, f x ∂quadrant) = bandQuartic (gaussianMoment s u) z := by
  intro f
  let g := fun j x => momentCoef z j * gaussianTerm s u j x
  have e : f = fun x => ∑ j ∈ Finset.range 7, g j x := by
    funext x
    let q := sectionQ u x.1 x.2
    have a : (∑ j ∈ Finset.range 7, momentCoef z j * (q-3)^j) = densityPoly z q := by
      rw [quartic_sum (fun j => (q-3)^j) z,density_expansion]
      simp [bandQuartic]
    change gaussianTerm s u 0 x * densityPoly z q = _
    rw [← a,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold g gaussianTerm q
    ring
  have i (j : ℕ) : Integrable (g j) quadrant :=
    (gaussian_integrable s hu j).const_mul (momentCoef z j)
  rw [e]
  refine ⟨integrable_finset_sum _ (fun j _ => i j),?_⟩
  rw [integral_finset_sum _ (fun j _ => i j),← quartic_sum]
  simp only [g,integral_const_mul,gaussianMoment]
end PlaneWave
