import Separated

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3800000

def monomialValue (u : ℝ) (k l : ℕ) :=
  ∑ j : Fin 4, tailValue ((1+2*rate4 j)*u) k *
    ∑ i : Fin 4, gain4 j * gain4 i * (l.factorial / (1+rate4 j+rate4 i)^(l+1))

def mixedIntegral (u : ℝ) (F : ℝ × ℝ → ℝ) (k l : ℕ) :=
  ∫ x, (x.1^k*x.2^l*F x)*gaussianWeight u x ∂quadrant

theorem monomial_value {u : ℝ} (hu : 0 ≤ u) (k l : ℕ) :
    mixedIntegral u (fun _ => 1) k l = monomialValue u k l := by
  let X := fun j => (1+2*rate4 j)*u
  let R := fun j i => 1+rate4 j+rate4 i
  let f := fun j i (x : ℝ × ℝ) => (gain4 j*gain4 i) *
    (tailTerm k (X j) x.1 * gammaTerm l (R j i) x.2)
  have px (j) : 0 ≤ X j := by have := rate_nonnegative j; unfold X; positivity
  have pr (j i) : 0 < R j i := by
    have a := rate_nonnegative j
    have b := rate_nonnegative i
    unfold R
    positivity
  have hf (j i) : Integrable (f j i) quadrant :=
    ((tail_integrable k (px j)).mul_prod (gamma_term (pr j i) l).1).const_mul _
  have e (x : ℝ × ℝ) : (x.1^k*x.2^l*1)*gaussianWeight u x = ∑ j, ∑ i, f j i x := by
    rw [gaussianWeight,weight_four,weight_four]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have a : exp (-rate4 j*(x.2+2*u*x.1)) * exp (-rate4 i*x.2) * exp (-x.1^2/2-u*x.1-x.2) =
        exp (-x.1^2/2-X j*x.1)*exp (-(R j i*x.2)) := by
      rw [← exp_add,← exp_add,← exp_add]
      unfold X R
      congr 1
      ring
    unfold f gammaTerm tailTerm
    linear_combination x.1^k*x.2^l*gain4 j*gain4 i*a
  unfold mixedIntegral monomialValue
  simp_rw [e]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun i _ => hf j i))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun i _ => hf j i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold f quadrant
  rw [integral_const_mul,integral_prod_mul (tailTerm k (X j)) (gammaTerm l (R j i)),
    (gamma_term (pr j i) l).2,show (∫ v in Ioi (0:ℝ), tailTerm k (X j) v) =
      tailValue (X j) k from tail_value (px j) k]
  unfold X R
  ring
end PlaneWave
