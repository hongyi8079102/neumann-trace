import CubeTiling
noncomputable section
namespace Mosaic
open PlaneWave Set
open scoped Classical
variable {d : ℕ} {t : ℝ}

def Pieces (U : Set (E d)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : J → Set (E d)),
    U = ⋃ i, P i ∧ ∀ i, IsOpen (P i) ∧ Convex ℝ (P i)

def RellichPieces (d : ℕ) : Prop :=
  ∀ U : Set (E d), Bornology.IsBounded U → Pieces U → CompactH1 U

theorem cube_pieces (d : ℕ) (t : ℝ) : Pieces (cube d t) := by
  refine ⟨Unit,inferInstance,fun _ => cube d t,by ext x;simp,fun _ => ⟨cube_open d t,?_⟩⟩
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

theorem joined_pieces {I : Type} [Fintype I] (p : I → E d) {S : I → Set (E d)}
    (s : ∀ i, Pieces (S i)) : Pieces (joined p S) := by
  unfold Pieces at s
  choose J inst P eq good using s
  letI : ∀ i, Fintype (J i) := inst
  refine ⟨Sigma J,inferInstance,fun k => (fun x => x-p k.1) ⁻¹' P k.1 k.2,?_,?_⟩
  · ext x
    simp [joined,eq]
  · rintro ⟨i,j⟩
    refine ⟨(good i j).1.preimage (continuous_id.sub continuous_const),?_⟩
    intro x hx y hy a b ha hb e
    change a • x + b • y - p i ∈ P i j
    rw [show a • x + b • y - p i = a • (x-p i) + b • (y-p i) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul]]
    exact (good i j).2 hx hy ha hb e

end Mosaic
