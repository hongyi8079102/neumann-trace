import Monomial

noncomputable section
namespace PlaneWave
open MeasureTheory
set_option maxHeartbeats 3600000

def shiftMoment (a b c e : ℝ) (M : ℕ → ℕ → ℝ) (k l : ℕ) :=
  a*M k l + b*M (k+1) l + c*M (k+2) l + e*M k (l+1)

theorem shift_integral {u : ℝ} (hu : 0 ≤ u) {F : ℝ × ℝ → ℝ} (h : PolyVT F)
    (a b c e : ℝ) :
    mixedIntegral u (fun x => (a+b*x.1+c*x.1^2+e*x.2)*F x) =
      shiftMoment a b c e (mixedIntegral u F) := by
  funext k l
  let g := fun (i j : ℕ) (x : ℝ × ℝ) => (x.1^i*x.2^j*F x)*gaussianWeight u x
  have i (m n : ℕ) : Integrable (g m n) quadrant :=
    gaussian_poly hu (((poly_first.pow m).mul (poly_second.pow n)).mul h)
  have ha := (i k l).const_mul a
  have hb := (i (k+1) l).const_mul b
  have hc := (i (k+2) l).const_mul c
  have he := (i k (l+1)).const_mul e
  calc
    _ = ∫ x, (((fun x => a*g k l x) + (fun x => b*g (k+1) l x)) +
        (fun x => c*g (k+2) l x)) x + e*g k (l+1) x ∂quadrant := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [Pi.add_apply,g]
      ring
    _ = _ := by
      rw [integral_add ((ha.add hb).add hc) he]
      simp only [Pi.add_apply]
      erw [integral_add (ha.add hb) hc,integral_add ha hb]
      simp only [integral_const_mul]
      rfl

def depthTable (u : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => monomialValue u
  | j+1 => shiftMoment (u^2-3) (2*u) 1 2 (depthTable u j)

theorem depth_integral {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    mixedIntegral u (fun x => (sectionQ u x.1 x.2-3)^j) = depthTable u j := by
  induction j with
  | zero => simp only [pow_zero,depthTable]; exact funext fun k => funext (monomial_value hu k)
  | succ j ih =>
    rw [depthTable,← ih,← shift_integral hu ((section_polynomial u).pow j)]
    apply congrArg (mixedIntegral u)
    funext x
    unfold sectionQ
    ring

def gaussianValue (s u : ℝ) (j : ℕ) :=
  let lift := shiftMoment (s+u^2) u 0 1
  lift (lift (depthTable u j)) 0 0

theorem gaussian_value (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    gaussianMoment s u = gaussianValue s u := by
  funext j
  let f := fun x : ℝ × ℝ => s+u^2+u*x.1+0*x.1^2+1*x.2
  have p : PolyVT f := by
    convert amplitude_polynomial s u using 1
    funext x
    unfold f
    ring
  have b := (section_polynomial u).pow j
  dsimp only [gaussianValue]
  rw [← depth_integral hu,← shift_integral hu b,← shift_integral hu (p.mul b) (s+u^2) u 0 1]
  unfold gaussianMoment mixedIntegral gaussianTerm
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  ring
end PlaneWave
