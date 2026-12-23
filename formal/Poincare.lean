import Interior
import ChordInterior
import ChordLimit
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory Set Filter
set_option maxHeartbeats 2000000
variable {d : ℕ} {V : Set (E d)} {u : State V} {g : Fin d → State V}

def regularize (h : Bornology.IsBounded V) (o : IsOpen V) (c : Convex ℝ V)
    (a : WeakGradient V u g) : Regular V u (dirichlet g) := by
  have m := o.measurableSet
  refine {
    F := fun n => blur (kernel d n) u
    G := fun n x => ∑ j, density (kernel d n) (g j) x
    smooth := fun n => blur_smooth _ _ h m
    cont := fun n => continuous_finset_sum _ fun j _ => density_cont _ _ m
    nn := fun n x => Finset.sum_nonneg fun j _ =>
      (sq_nonneg _).trans (blur_estimate _ _ h m _)
    int := fun n => integrable_finset_sum _ fun j _ => density_int _ _ m
    mass := ?_
    approx := blur_limit h m u
    control := ?_ }
  · intro n
    rw [integral_finset_sum _ (fun j _ => density_int _ _ m)]
    simp only [density_mass _ _ m,dirichlet,le_refl]
  · intro x hx y hy
    filter_upwards [inner_balls o c hx hy] with n hn
    intro t ht v
    refine (derivative_sq _ v).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _))
    rw [interior_deriv _ h m a (hn t ht)]
    exact blur_estimate _ _ h m _

theorem poincare {δ : ℝ} (h : Bornology.IsBounded V) (o : IsOpen V)
    (c : Convex ℝ V) (p : fits V δ) (a : WeakGradient V u g) :
    ∃ z : ℂ, (∫ x in V, ‖u x-z‖^2) ≤ 4*2^d*δ^2*dirichlet g :=
  approximation (regularize h o c a) p h o.measurableSet

end Rellich
