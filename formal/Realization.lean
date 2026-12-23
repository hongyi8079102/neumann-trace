import LocalLaw
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 2100000
variable {d : ℕ} {A : Type} [Fintype A] {Q : Set (E d)}
  {S : A → Set (E d)} {w : A → ℝ} {η : ℝ}

theorem realize (h : Tiles Q S w) (q : 0 < volume.real Q) (t : LocalLaw Q S w η)
    (he : 0 < η) (hu : η ≤ fill/2) :
    ∃ N : ℕ, ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → E d),
      Packing p Q → N ≤ Fintype.card J →
      ∃ l : J → A, let D := joined p (S ∘ l)
                   let B := outerBox p Q
                   fill/2 * volume.real B ≤ volume.real D ∧
                   ∀ x, |covariogram D x - (fill * covariogram B x + taper Q stripeCorr x)| ≤
                     3*η/fill := by
  obtain ⟨N,H⟩ := assemble_correlation h he
  refine ⟨N,?_⟩
  intro J _ _ p a n
  obtain ⟨l,b⟩ := H p a n
  let D := joined p (S ∘ l)
  let B := outerBox p Q
  have o : IsOpen D := joined_open (fun i => h.opened (l i))
  have m : IsOpen B := joined_open (fun _ => h.tile_open)
  have e : volume.real B = (Fintype.card J:ℝ) * volume.real Q :=
    outer_volume a.disjoint h.tile_open h.finite
  have u : 0 < volume.real B := by rw [e];positivity
  have v : |volume.real D - fill*volume.real B| ≤ η*volume.real B := by
    have z := b 0
    change |cross D D 0 - (fill^2*cross B B 0 + Fintype.card J *
      (sameTile w S 0 - fill^2*cross Q Q 0))| ≤ η * volume.real B at z
    rw [cross_zero o.measurableSet,cross_zero m.measurableSet,same_zero h,
      cross_zero h.tile_open.measurableSet,e] at z
    rw [e]
    ring_nf at z ⊢
    exact z
  have g : fill/2 * volume.real B ≤ volume.real D := by
    linarith only [(abs_le.mp v).1,mul_le_mul_of_nonneg_right hu u.le]
  have vp : 0 < volume.real D := (mul_pos (by unfold fill;norm_num) u).trans_le g
  have vf : volume D ≠ ⊤ := by
    intro bad
    simp [Measure.real,bad] at vp
  refine ⟨l,g,?_⟩
  intro x
  rw [cross_cov o.measurableSet]
  apply normalized_gap u vp (cross_le o vf x) v
  rw [cross_cov m.measurableSet,taper,cross_cov h.tile_open.measurableSet]
  let W := fill^2 * cross B B x + (Fintype.card J:ℝ) *
    (sameTile w S x - fill^2 * cross Q Q x)
  have k : |cross D D x - W| ≤ η*volume.real B := b x
  have j : |W - fill*volume.real B * (fill * (cross B B x / volume.real B) +
      cross Q Q x / volume.real Q * stripeCorr x)| ≤ η*volume.real B := by
    have r := mul_le_mul_of_nonneg_left (t x) (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))] at r
    rw [← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))] at r
    have eq : fill*volume.real B * (fill * (cross B B x / volume.real B) +
        cross Q Q x / volume.real Q * stripeCorr x) =
        fill^2 * cross B B x + Fintype.card J * (fill * stripeCorr x * cross Q Q x) := by
      rw [mul_add,show fill*volume.real B*(fill*(cross B B x / volume.real B)) =
        fill^2 * cross B B x by field_simp;ring,e]
      field_simp
      ring
    rw [eq,e]
    unfold W
    ring_nf at r ⊢
    exact r
  refine (abs_sub_le _ W _).trans ?_
  linarith only [k,j]

end Mosaic
