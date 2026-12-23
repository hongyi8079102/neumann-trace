import Realization
import BoxGeometry
import PieceCover
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 1800000
variable {d : ℕ}

/-- One cube only. The alphabet, law and patterns can depend on its size and tolerance. -/
def LocalPatterns (d : ℕ) : Prop :=
  ∀ t η : ℝ, 0 < t → 0 < η →
    ∃ (A : Type) (_ : Fintype A) (S : A → Set (E d)) (w : A → ℝ),
      Tiles (cube d t) S w ∧ LocalLaw (cube d t) S w η ∧ ∀ a, Pieces (S a)

theorem stage (hd : 2 ≤ d) (patterns : LocalPatterns d) (compact : RellichPieces d)
    {t η : ℝ} (ht : 0 < t) (he : 0 < η) (hu : η ≤ fill/2) :
    ∃ (n : ℕ) (D : Set (E d)), 0 < n ∧ Admissible D ∧ Admissible (bigBox d n t) ∧
      D ⊆ bigBox d n t ∧ fill/2 * volume.real (bigBox d n t) ≤ volume.real D ∧
      ∀ x, |covariogram D x - (fill * covariogram (bigBox d n t) x +
        taper (cube d t) stripeCorr x)| ≤ 3*η/fill := by
  obtain ⟨A,inst,S,w,h,z,pieces⟩ := patterns t η ht he
  obtain ⟨N,k⟩ := realize h (cube_mass _ ht) z he hu
  let n := N+1
  have hn : 0 < n := by omega
  letI : NeZero n := ⟨hn.ne'⟩
  have c : N ≤ Fintype.card (Grid d n) := by
    simp only [Grid,Fintype.card_fun,Fintype.card_fin]
    exact (Nat.le_succ N).trans (Nat.le_self_pow (by omega : d ≠ 0) n)
  obtain ⟨l,g,f⟩ := k _ (grid_pack d n ht) c
  let D := joined (site t) (S ∘ l)
  have sub : D ⊆ bigBox d n t := by
    rintro x ⟨i,a⟩
    exact ⟨i,h.inside (l i) a⟩
  have b : Bornology.IsBounded (bigBox d n t) :=
    (cube_bounded (by positivity : 0 < 3*(n:ℝ)*t)).subset (box_in hn ht)
  have u : 0 < volume.real (bigBox d n t) := by
    rw [bigBox,outer_volume (grid_pack d n ht).disjoint h.tile_open h.finite]
    exact mul_pos (by positivity) (cube_mass _ ht)
  have v : 0 < volume.real D := (mul_pos (by unfold fill;norm_num) u).trans_le g
  have m : D.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e] at v
    simp at v
  refine ⟨n,D,hn,⟨joined_open (fun i => h.opened (l i)),m,b.subset sub,
    compact D (b.subset sub) (joined_pieces _ fun i => pieces (l i))⟩,
    ⟨joined_open (fun _ => h.tile_open),(cube_nonempty ht).mono cube_in,b,?_⟩,sub,g,f⟩
  exact compact _ b (joined_pieces _ fun _ => cube_pieces d t)

end Mosaic
