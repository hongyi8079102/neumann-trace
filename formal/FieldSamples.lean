import FieldKernel
import StripeStage
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Metric Filter
open scoped Classical
set_option maxHeartbeats 2300000
variable {d : ℕ} {A I : Type} {Q : Set (E d)} {S : A → Set (E d)}
  {w : A → ℝ} {η u : ℝ} {p : I → E d}

def cells (u : ℝ) (bit : A → I → Prop) (a : A) (i : I) : Set (E d) :=
  if bit a i then cube d u else ∅

theorem cell_sub (bit : A → I → Prop) (a : A) (i : I) :
    cells (d:=d) u bit a i ⊆ cube d u := by
  unfold cells
  split
  · exact Subset.rfl
  · exact empty_subset _

theorem cell_mark (sep : separate p (cube d u)) (bit : A → I → Prop)
    {r : E d} {i : I} (h : r-p i ∈ cube d u) (a : A) :
    mark (joined p (cells u bit a)) r = if bit a i then 1 else 0 := by
  by_cases b : bit a i
  · have v : r ∈ joined p (cells u bit a) := ⟨i,by simpa [cells,b] using h⟩
    simp [mark,v,b]
  · have v : r ∉ joined p (cells u bit a) := by
      rintro ⟨j,hj⟩
      obtain rfl := sep r j i (cell_sub bit a j hj) h
      simp [cells,b] at hj
    simp [mark,v,b]

theorem sample_patterns [Fintype I] (field : BinaryField d) (he : 0 < η) (o : IsOpen Q)
    (fin : volume Q ≠ ⊤) (sep : separate p (cube d u))
    (sub : outerBox p (cube d u) ⊆ Q) (cover : outerBox p (cube d u) =ᵐ[volume] Q)
    (close : ∀ r x i j, r-p i ∈ cube d u → r+x-p j ∈ cube d u →
      |joint (p j-p i) - joint x| ≤ η) :
    ∃ (A : Type) (_ : Fintype A) (S : A → Set (E d)) (w : A → ℝ),
      Tiles Q S w ∧ LocalLaw Q S w η ∧ ∀ a, Pieces (S a) := by
  obtain ⟨B,inst,v,bit,hv,m,k⟩ := field I inferInstance p
  let U (a : B) := joined p (cells u bit a)
  have h (a : B) : U a ⊆ Q := by
    rintro x ⟨i,t⟩
    exact sub ⟨i,cell_sub bit a i t⟩
  have z (a : B) (r : E d) (hr : r ∉ Q) : mark (U a) r = 0 :=
    indicator_of_notMem (fun e => hr (h a e)) _
  have c : ∀ᵐ r ∂volume, r ∈ Q → ∃ i, r-p i ∈ cube d u := by
    filter_upwards [cover] with r e
    exact fun g => Eq.mpr e g
  have tiles : Tiles Q U v := by
    refine ⟨hv,o,fin,h,fun a => joined_open (fun i => ?_),?_⟩
    · unfold cells
      split
      · exact cube_open _ _
      · exact isOpen_empty
    filter_upwards [c] with r hr
    by_cases b : r ∈ Q
    · obtain ⟨i,hi⟩ := hr b
      simp only [U,cell_mark sep bit hi,m]
      simp [mark,b]
    · simp only [fun a => z a r b,mul_zero,Finset.sum_const_zero]
      simp [mark,b]
  refine ⟨B,inst,U,v,tiles,law_by_pairs tiles ?_,fun a => joined_pieces p ?_⟩
  · intro x
    filter_upwards [c,(measurePreserving_add_right volume x).quasiMeasurePreserving.ae c] with r e f
    by_cases a : r ∈ Q
    · by_cases b : r+x ∈ Q
      · obtain ⟨i,hi⟩ := e a
        obtain ⟨j,hj⟩ := f b
        simp only [U,cell_mark sep bit hi,cell_mark sep bit hj,k]
        simpa [mark,a,b] using close r x i j hi hj
      · simp only [fun a => z a (r+x) b,mul_zero,Finset.sum_const_zero]
        simpa [mark,a,b] using he.le
    · simp only [fun i => z i r a,zero_mul,mul_zero,Finset.sum_const_zero]
      simp [mark,a]
  · intro i
    unfold cells
    split
    · exact cube_pieces d u
    · exact ⟨Empty,inferInstance,fun _ => ∅,by simp,fun i => nomatch i⟩

end Mosaic
