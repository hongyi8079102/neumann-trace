import TileMean
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 1800000

variable {d : ℕ} {A : Type} [Fintype A] {Q : Set (E d)}
  {S : A → Set (E d)} {w : A → ℝ} {η : ℝ}

def LocalLaw (Q : Set (E d)) (S : A → Set (E d)) (w : A → ℝ) (η : ℝ) : Prop :=
  ∀ x, |sameTile w S x - fill^2 * cross Q Q x - fill * stripeCorr x * cross Q Q x| ≤
    η * volume.real Q

theorem assemble_correlation (h : Tiles Q S w) (he : 0 < η) :
    ∃ N : ℕ, ∀ {J : Type} [Fintype J] (p : J → E d), Packing p Q → N ≤ Fintype.card J →
      ∃ l : J → A, ∀ x,
      |cross (joined p (S ∘ l)) (joined p (S ∘ l)) x -
        (fill^2 * cross (outerBox p Q) (outerBox p Q) x +
          Fintype.card J * (sameTile w S x - fill^2 * cross Q Q x))| ≤
        η * volume.real (outerBox p Q) := by
  let m : ℝ := Fintype.card (A × A)
  have mp : 0 ≤ m := by unfold m;positivity
  obtain ⟨N,H⟩ := all_offsets (X:=E d) h.law (show 0 < η/(m+1) by positivity)
  refine ⟨N,?_⟩
  intro J _ p a b
  obtain ⟨l,hl⟩ := H p a.inj b
  refine ⟨l,fun x => ?_⟩
  rw [← mean_score a.disjoint h,outer_volume a.disjoint h.tile_open h.finite]
  refine (spatial_error a h.tile_open h.finite h.inside h.opened
    (by positivity : 0 ≤ η/(m+1)*Fintype.card J) (w:=w) (l:=l) hl x).trans ?_
  have v : 0 ≤ volume.real Q := measureReal_nonneg
  have e : m * (η/(m+1)) ≤ η := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (Fintype.card J : ℝ)]
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem cross_le (o : IsOpen Q) (h : volume Q ≠ ⊤) (x : E d) :
    |cross Q Q x| ≤ volume.real Q := by
  rw [← integral_indicator_one o.measurableSet]
  refine (cross_mono (U:=Q) (V:=Q) Subset.rfl Subset.rfl o.measurableSet h x).trans ?_
  apply integral_mono (cross_int o.measurableSet o.measurableSet h x) (mark_int o.measurableSet h)
  intro r
  exact mul_le_of_le_one_right (mark_nonneg Q r) (by by_cases b : r+x ∈ Q <;> simp [mark,b])

theorem normalized_gap {m v C F : ℝ} (hm : 0 < m) (hv : 0 < v)
    (a : |C| ≤ v) (b : |v-fill*m| ≤ η*m) (e : |C-fill*m*F| ≤ 2*η*m) :
    |C/v-F| ≤ 3*η/fill := by
  have k : 0 < fill := by unfold fill;norm_num
  have u : |C/v| ≤ 1 := by
    rw [abs_div,abs_of_pos hv,div_le_iff₀ hv,one_mul]
    exact a
  have r : |(fill*m-v)*(C/v)| ≤ η*m := by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) u).trans b
  apply le_of_mul_le_mul_left _ (mul_pos k hm)
  rw [
    (show fill*m * |C/v-F| = |fill*m * (C/v-F)| by rw [abs_mul,abs_of_pos (mul_pos k hm)])]
  have w : fill*m * (C/v-F) = (fill*m-v)*(C/v) + (C-fill*m*F) := by field_simp;ring
  rw [w,show fill*m * (3*η/fill) = 3*η*m by field_simp;ring]
  exact (abs_add_le _ _).trans (by linarith only [r,e])

end Mosaic
