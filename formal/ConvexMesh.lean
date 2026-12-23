import Subcubes
import CovIdentity
import WeakCut
noncomputable section
namespace Rellich
open PlaneWave Mosaic MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 1600000
variable {d : ℕ} {V : Set (E d)} {δ : ℝ}

structure Mesh (V : Set (E d)) (δ : ℝ) (I : Type) where
  P : I → Set (E d)
  sub : ∀ i, P i ⊆ V
  op : ∀ i, IsOpen (P i)
  convex : ∀ i, Convex ℝ (P i)
  small : ∀ i, fits (P i) δ
  sep : ∀ x i j, x ∈ P i → x ∈ P j → i=j
  cover : V =ᵐ[volume] ⋃ i, P i

theorem convex_cube (d : ℕ) (t : ℝ) : Convex ℝ (cube d t) := by
  intro x hx y hy a b ha hb e i
  rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,abs_lt]
  have u := abs_lt.mp (hx i)
  have v := abs_lt.mp (hy i)
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [zero_add] at e
    simpa [e] using v
  have f := congrArg (fun c => c*t) e
  constructor
  · linarith only [f,mul_lt_mul_of_pos_left u.1 h,mul_le_mul_of_nonneg_left v.1.le hb]
  · linarith only [f,mul_lt_mul_of_pos_left u.2 h,mul_le_mul_of_nonneg_left v.2.le hb]

theorem mesh_exists (h : Bornology.IsBounded V) (o : IsOpen V) (c : Convex ℝ V)
    (p : 0 < δ) : ∃ n : ℕ, Nonempty (Mesh V δ (Grid d n)) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp h
  let t := |R|+1
  have ht : 0 < t := by unfold t;positivity
  have inc : V ⊆ cube d t := by
    intro x hx j
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le x j).trans (hR x hx)).trans_lt
      ((le_abs_self R).trans_lt (lt_add_one _))
  obtain ⟨n,hn⟩ := exists_nat_gt (2*((d:ℝ)+1)*t/δ)
  have pn : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let u := t/n
  have hu : 0 < u := div_pos ht pn
  have eq : (n:ℝ)*u=t := mul_div_cancel₀ _ pn.ne'
  have D : 2*((d:ℝ)+1)*u < δ := by
    rw [show u=t/n from rfl,← mul_div_assoc,div_lt_iff₀ pn,mul_comm δ]
    exact (div_lt_iff₀ p).mp hn
  let a : Grid d n → E d := centers u
  let P (i : Grid d n) := V ∩ (fun x => x-a i) ⁻¹' cube d u
  refine ⟨n,⟨P,fun _ => inter_subset_left,fun i => o.inter
    ((cube_open d u).preimage (continuous_id.sub continuous_const)),?_,?_,
    fun x i j hx hy => centers_sep d n hu x i j hx.2 hy.2,?_⟩⟩
  · intro i
    apply c.inter
    intro x hx y hy r s hr hs e
    change r • x + s • y - a i ∈ cube d u
    rw [show r • x + s • y - a i = r • (x-a i) + s • (y-a i) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul]]
    exact convex_cube d u hx hy hr hs e
  · intro i x hx y hy
    rw [← sub_sub_sub_cancel_right x y (a i)]
    exact (norm_sub_le _ _).trans_lt ((add_le_add (cube_norm hx.2 hu)
      (cube_norm hy.2 hu)).trans_lt (by linarith only [D]))
  · filter_upwards [partition_ae d hu ht eq] with x hx
    apply propext
    constructor
    · intro hxV
      have k : x ∈ outerBox a (cube d u) := (show x ∈ outerBox a (cube d u) ↔
        x ∈ cube d t from iff_of_eq hx).mpr (inc hxV)
      obtain ⟨i,hi⟩ := k
      exact mem_iUnion.mpr ⟨i,hxV,hi⟩
    · intro hxV
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxV
      exact hi.1

variable {I : Type} [Fintype I] (A : Mesh V δ I)
include A in
theorem split_norm (u : State V) : ‖u‖^2 = ∑ i, ‖part (A.sub i) u‖^2 := by
  have k : IntegrableOn (fun x => ‖u x‖^2) V :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  rw [state_norm u (EventuallyEq.refl _ _),setIntegral_congr_set A.cover,
    integral_fintype_iUnion (fun i => (A.op i).measurableSet)
      (fun i j e => disjoint_left.mpr fun x hx hy => e (A.sep x i j hx hy))
      (fun i => k.mono_set (A.sub i))]
  exact Finset.sum_congr rfl fun i _ => (state_norm _ (part_ae (A.sub i) u)).symm

include A in
theorem split_energy (g : Fin d → State V) :
    (∑ i, dirichlet (fun j => part (A.sub i) (g j))) = dirichlet g := by
  unfold dirichlet
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (split_norm A (g j)).symm

end Rellich
