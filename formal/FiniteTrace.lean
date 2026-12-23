import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trace minorant from an actual finite Hermitian matrix.
The columns of the compression are arbitrary trial coefficients.
No eigenvalue inequalities are postulated. -/
noncomputable section
namespace FiniteTrace
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 3000000
variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}

/-- Every positive compression has at most N columns. -/
def IndexBound (A : Matrix (Fin m) (Fin m) ℂ) (N : ℕ) : Prop :=
  ∀ (r : ℕ) (B : Matrix (Fin m) (Fin r) ℂ), (Bᴴ * A * B).PosDef → r ≤ N

theorem spectral_count (h : A.IsHermitian) {N : ℕ} (hN : IndexBound A N) :
    Fintype.card {i // 0 < h.eigenvalues i} ≤ N := by
  let I := {i // 0 < h.eigenvalues i}
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let f : Fin (Fintype.card I) → Fin m := fun i => (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let U : Matrix (Fin m) (Fin m) ℂ := h.eigenvectorUnitary
  have d : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.star_mul_self_mul_eq_diagonal
  have comp := congrArg (fun W : Matrix (Fin m) (Fin m) ℂ => W.submatrix f f) d
  dsimp only at comp
  rw [submatrix_mul _ _ _ _ _ Function.bijective_id,
    submatrix_mul _ _ _ _ _ Function.bijective_id,submatrix_id_id,
    submatrix_diagonal _ f inj] at comp
  apply hN _ (U.submatrix id f)
  rw [conjTranspose_submatrix,comp]
  apply Matrix.PosDef.diagonal
  intro i
  exact RCLike.ofReal_pos.mpr (e i).property

theorem tr_spectrum (h : A.IsHermitian) :
    ∑ i, (A i i).re = ∑ i, h.eigenvalues i := by
  have a := congrArg Matrix.trace h.star_mul_self_mul_eq_diagonal
  rw [trace_mul_cycle,h.eigenvectorUnitary.property.2,Matrix.one_mul,trace_diagonal] at a
  have b := congrArg Complex.re a
  simpa [Matrix.trace,Complex.re_sum,RCLike.ofReal_eq_complex_ofReal] using b

theorem trsq_spectrum (h : A.IsHermitian) :
    ∑ i, ∑ j, Complex.normSq (A i j) = ∑ i, h.eigenvalues i ^ 2 := by
  let U := h.eigenvectorUnitary
  let D : Matrix (Fin m) (Fin m) ℂ := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have d : star (U : Matrix (Fin m) (Fin m) ℂ) * A * U.val = D :=
    h.star_mul_self_mul_eq_diagonal
  have e : star U.val * (A * A) * U.val = D * D := by
    rw [← d]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val (star U.val), U.property.2, Matrix.one_mul]
  have a := congrArg Matrix.trace e
  rw [trace_mul_cycle,U.property.2,Matrix.one_mul] at a
  unfold D at a
  rw [diagonal_mul_diagonal,trace_diagonal] at a
  have b := congrArg Complex.re a
  have hz (i j : Fin m) : (A i j * A j i).re = Complex.normSq (A i j) := by
    have hji : A j i = star (A i j) := (congrArg (fun M => M j i) h.eq).symm
    rw [hji,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  simpa only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply, Complex.re_sum, hz,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq] using b

theorem scalar (t u : ℝ) (ht : 0 ≤ t) :
    2*t*u - t^2*u^2 ≤ if 0 < u then 1 else 0 := by
  split
  · linarith only [sq_nonneg (1-t*u)]
  · rename_i hl
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hl),sq_nonneg (t*u)]

theorem minorant (h : A.IsHermitian) {N : ℕ} (hN : IndexBound A N)
    {t : ℝ} (ht : 0 ≤ t) :
    2*t*(∑ i, (A i i).re) - t^2*(∑ i, ∑ j, Complex.normSq (A i j)) ≤ N := by
  rw [tr_spectrum h,trsq_spectrum h,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  have hnum := spectral_count h hN
  rw [Fintype.card_subtype] at hnum
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => scalar t (h.eigenvalues i) ht)).trans ?_
  rw [Finset.sum_boole]
  exact_mod_cast hnum
end FiniteTrace
