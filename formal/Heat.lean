import Base
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/- The one-dimensional entropy estimate, including the integration by parts.
   In the notation of the article u=g, v=g', w=g''. -/
noncomputable section
namespace Heat
open MeasureTheory Filter Topology
set_option maxHeartbeats 3000000

def D (x : ℝ) := x*(1-x)
def phi (x : ℝ) := (1-2*x)/D x
def flux (u v : ℝ → ℝ) (x : ℝ) := (4/9)*phi (u x)*v x^3

theorem phi_deriv (t : ℝ) (h : 0 < D t) :
    HasDerivAt phi (-2 / D t - phi t ^ 2) t := by
  have a : HasDerivAt D (1-2*t) t := by
    have T := (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)
    convert T using 1
    · ring
  have b := (((hasDerivAt_id' t).const_mul (2:ℝ)).const_sub 1).fun_div a h.ne'
  convert b using 1
  · unfold phi
    field_simp
    ring

theorem flux_deriv {u v w : ℝ → ℝ} {x : ℝ}
    (h : 0 < D (u x)) (a : HasDerivAt u (v x) x) (b : HasDerivAt v (w x) x) :
    HasDerivAt (flux u v)
      ((w x)^2 - 8/9 * ((v x)^4 / D (u x)) -
        (w x - 2/3*phi (u x)*(v x)^2)^2) x := by
  have c := ((phi_deriv _ h).comp x a).const_mul ((4:ℝ)/9)
  have e := c.fun_mul (b.fun_pow 3)
  convert e using 1
  · simp only [Function.comp_apply]
    norm_num
    ring

theorem line {u v w : ℝ → ℝ}
    (h : ∀ x, 0 < D (u x)) (a : ∀ x, HasDerivAt u (v x) x)
    (b : ∀ x, HasDerivAt v (w x) x)
    (left : Tendsto (flux u v) atBot (𝓝 0))
    (right : Tendsto (flux u v) atTop (𝓝 0))
    (i : Integrable fun x => w x ^ 2)
    (j : Integrable fun x => v x ^ 4 / D (u x))
    (k : Integrable fun x => (w x - 2/3*phi (u x)*(v x)^2)^2) :
    (8:ℝ)/9 * (∫ x, v x ^ 4 / D (u x)) ≤ ∫ x, w x ^ 2 := by
  have e := integral_of_hasDerivAt_of_tendsto
    (fun x => flux_deriv (h x) (a x) (b x)) ((i.sub (j.const_mul _)).sub k) left right
  have hi : Integrable (fun x => w x ^ 2 - 8/9 * (v x ^ 4 / D (u x))) := i.sub (j.const_mul _)
  rw [integral_sub hi k, integral_sub i (j.const_mul (8/9)),
    integral_const_mul] at e
  have p : 0 ≤ ∫ x, (w x - 2/3*phi (u x)*(v x)^2)^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  linarith only [e,p]

-- Weighted Cauchy inequality via a quadratic minorant. No division by a
-- possibly vanishing integral is needed.
theorem moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h f : X → ℝ} (pos : ∀ x, 0 < h x) (ih : Integrable h μ)
    (iv : Integrable f μ) (iw : Integrable (fun x => f x ^ 2 / h x) μ)
    (p : 0 < ∫ x, h x ∂μ) {L : ℝ}
    (step : 8/9 * (∫ x, f x ^ 2 / h x ∂μ) ≤ L) :
    8/9 * (∫ x, f x ∂μ)^2 ≤ (∫ x, h x ∂μ)*L := by
  let z := (∫ x, f x ∂μ)/(∫ x, h x ∂μ)
  have e := integral_mono ((iv.const_mul (2*z)).sub (ih.const_mul (z^2))) iw
    (fun x => by
      dsimp
      rw [le_div_iff₀ (pos x)]
      nlinarith only [sq_nonneg (f x-z*h x)])
  simp only [Pi.sub_apply] at e
  rw [integral_sub (iv.const_mul (2*z)) (ih.const_mul (z^2)), integral_const_mul, integral_const_mul] at e
  have p1 := mul_le_mul_of_nonneg_right e p.le
  have p2 := mul_le_mul_of_nonneg_left step p.le
  have hz : z*(∫ x, h x ∂μ) = (∫ x, f x ∂μ) := div_mul_cancel₀ _ p.ne'
  have hz2 := congrArg (fun t : ℝ => t*(∫ x, f x ∂μ)) hz
  have hz3 := congrArg (fun t : ℝ => t^2) hz
  linarith only [p1,p2,hz2,hz3]
end Heat
