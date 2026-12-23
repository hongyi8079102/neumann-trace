import ConvexMesh
noncomputable section
namespace Rellich
open PlaneWave Mosaic MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 1600000
variable {d : ℕ} {V : Set (E d)} {δ : ℝ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem sum_ae (f : I → State V) (s : Finset I) :
    ∀ᵐ x ∂volume.restrict V, (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih,Lp.coeFn_add (f i) (∑ j ∈ s, f j)] with x hx e
    rw [e,Pi.add_apply,hx]

variable (A : Mesh V δ I) (h : Bornology.IsBounded V)

def basisCell (A : Mesh V δ I) (h : Bornology.IsBounded V) (i : I) : State V :=
  indicatorConstLp 2 (A.op i).measurableSet
    (ne_of_lt ((Measure.restrict_le_self (μ:=volume) (s:=V) (A.P i)).trans_lt
      (h.subset (A.sub i)).measure_lt_top)) (1:ℂ)

include h A in
theorem cell_value (c : I → ℂ) (i : I) :
    (⇑(∑ j, c j • basisCell A h j)) =ᵐ[volume.restrict (A.P i)] fun _ => c i := by
  have e (j : I) : ∀ᵐ x ∂volume.restrict V, (c j • basisCell A h j : State V) x =
      c j * (A.P j).indicator (fun _ => (1:ℂ)) x := by
    have l : ⇑(basisCell A h j) =ᵐ[volume.restrict V] (A.P j).indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [l,Lp.coeFn_smul (c j) (basisCell A h j)] with x hx he
    rw [he,Pi.smul_apply,hx,smul_eq_mul]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (A.sub i)
    (sum_ae (fun j => c j • basisCell A h j) Finset.univ),
    ae_restrict_of_ae_restrict_of_subset (A.sub i) (ae_all_iff.mpr e),
    ae_restrict_mem (A.op i).measurableSet] with x hx he hi
  rw [hx,Finset.sum_eq_single i]
  · rw [he,indicator_of_mem hi,mul_one]
  · intro j _ hji
    rw [he,indicator_of_notMem (fun hj => hji (A.sep x j i hj hi)),mul_zero]
  · simp

include h A in
theorem cell_error (c : I → ℂ) (u : State V) (i : I) :
    ‖part (A.sub i) (u - ∑ j, c j • basisCell A h j)‖^2 =
      ∫ x in A.P i, ‖part (A.sub i) u x - c i‖^2 := by
  apply state_norm
  refine (part_ae (A.sub i) _).trans ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (A.sub i)
    (Lp.coeFn_sub u (∑ j, c j • basisCell A h j)),cell_value A h c i,part_ae (A.sub i) u]
    with x e l k
  rw [e,Pi.sub_apply,l,k]

end Rellich
