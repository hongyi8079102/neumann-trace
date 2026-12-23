import SectionChange
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
namespace PlaneWave
open Real Set MeasureTheory
set_option maxHeartbeats 3000000

abbrev quadrant := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))

/- Closure under finite linear combinations of bivariate monomials. -/
def PolyVT (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ P : (ℝ × ℝ → ℝ) → Prop, (∀ (a : ℝ) (i j : ℕ), P (fun x => a*x.1^i*x.2^j)) →
    (∀ f g, P f → P g → P (fun x => f x + g x)) → P f

variable {f g : ℝ × ℝ → ℝ}

theorem poly_const (a : ℝ) : PolyVT (fun _ => a) := by
  intro P m _
  simpa using m a 0 0

theorem poly_first : PolyVT (fun x => x.1) := by
  intro P m _
  simpa using m 1 1 0

theorem poly_second : PolyVT (fun x => x.2) := by
  intro P m _
  simpa using m 1 0 1

theorem PolyVT.add (hf : PolyVT f) (hg : PolyVT g) : PolyVT (fun x => f x+g x) :=
  fun P m a => a f g (hf P m a) (hg P m a)

theorem PolyVT.mul (hf : PolyVT f) (hg : PolyVT g) : PolyVT (fun x => f x*g x) := by
  intro P m a
  refine hf (fun p => P (fun x => p x * g x)) ?_ ?_
  · intro b i j
    refine hg (fun p => P (fun x => b*x.1^i*x.2^j*p x)) ?_ ?_
    · intro c k l
      convert m (b*c) (i+k) (j+l) using 1
      funext x
      ring
    · intro r s hr hs
      simp only [mul_add]
      exact a _ _ hr hs
  · intro r s hr hs
    simp only [add_mul]
    exact a _ _ hr hs

theorem PolyVT.pow (hf : PolyVT f) (n : ℕ) : PolyVT (fun x => f x^n) := by
  induction n with
  | zero => simpa using poly_const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem poly_integrable {w : ℝ × ℝ → ℝ} (hf : PolyVT f)
    (hw : Continuous w) (bound : ∀ v t : ℝ, 0 < v → 0 < t →
      |w (v,t)| ≤ 2 * (exp (-(1/2)*v^2)*exp (-t))) :
    Integrable (fun x => f x*w x) quadrant := by
  refine hf (fun g => Integrable (fun x => g x*w x) quadrant) ?_ ?_
  · intro a i j
    have c := integrableOn_rpow_mul_exp_neg_mul_sq (s:=(i:ℝ)) (b:=1/2)
      (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    have e := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(j:ℝ)) (p:=1) (b:=1)
      (by linarith [Nat.cast_nonneg (α:=ℝ) j]) le_rfl zero_lt_one
    simp only [rpow_natCast,rpow_one,neg_mul,one_mul] at c e
    apply ((Integrable.mul_prod c e).const_mul (2*|a|)).mono' (by fun_prop)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with x hx
    have vp : 0 < x.1 := hx.1
    have tp : 0 < x.2 := hx.2
    dsimp
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (pow_pos vp i),abs_of_pos (pow_pos tp j)]
    apply (mul_le_mul_of_nonneg_left (bound x.1 x.2 vp tp) (by positivity)).trans
    simp only [neg_mul]
    exact le_of_eq (by ring)
  · intro r s hr hs
    simp only [add_mul]
    exact hr.add hs
end PlaneWave
