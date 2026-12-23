import TileOverlap
import Discrepancy
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {d : ℕ} {Q : Set (E d)} {I : Type} [Fintype I] {p : I → E d}

theorem joined_cross {S : I → Set (E d)} (a : separate p Q) (s : ∀ i, S i ⊆ Q)
    (o : ∀ i, IsOpen (S i)) (h : volume Q ≠ ⊤) (x : E d) :
    cross (joined p S) (joined p S) x =
      ∑ e : I × I, cross (S e.1) (S e.2) (x - delta p e) := by
  let F := fun (e : I × I) (r : E d) => mark (S e.1) r * mark (S e.2) (r+(x-delta p e))
  have i (e : I × I) : Integrable (F e) := cross_int (o _).measurableSet (o _).measurableSet
    (measure_ne_top_of_subset (s _) h) _
  have w (r : E d) : mark (joined p S) r * mark (joined p S) (r+x) =
      ∑ e : I × I, F e (r-p e.1) := by
    rw [joined_mark a s,joined_mark a s,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F,delta,show r-p i+(x-(p j-p i)) = r+x-p j by abel]
  unfold cross
  simp_rw [w]
  rw [integral_finset_sum _ (fun e _ => (i e).comp_sub_right (p e.1))]
  exact Finset.sum_congr rfl fun e _ => integral_sub_right_eq_self (F e) _

/-- Both the tiles and the translates by distinct displacement vectors are disjoint. -/
structure Packing (p : I → E d) (Q : Set (E d)) : Prop where
  inj : Function.Injective p
  disjoint : separate p Q
  unique : ∀ x z, z ∈ offsets p → ∀ z', z' ∈ offsets p → x-z ∈ Q → x-z' ∈ Q → z = z'

theorem offset_envelope (a : Packing p Q) (o : IsOpen Q) (h : volume Q ≠ ⊤) (x : E d) :
    ∑ z ∈ offsets p, cross Q Q (x-z) ≤ volume.real Q := by
  have m := o.measurableSet
  have b (r : E d) : ∑ z ∈ offsets p, mark Q (r+(x-z)) ≤ 1 := by
    by_cases u : ∃ z ∈ offsets p, r+x-z ∈ Q
    · obtain ⟨z,hz,k⟩ := u
      rw [Finset.sum_eq_single z]
      · simp [mark,← add_sub_assoc,k]
      · intro z' hz' ne
        have t : r+x-z' ∉ Q := fun t => ne (a.unique (r+x) _ hz' _ hz t k)
        simp [mark,← add_sub_assoc,t]
      · exact fun t => False.elim (t hz)
    · push_neg at u
      have j : ∑ z ∈ offsets p, mark Q (r+(x-z)) = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [mark,← add_sub_assoc,u z hz]
      rw [j];exact zero_le_one
  have i (z : E d) := cross_int m m h (x-z)
  unfold cross
  rw [← integral_finset_sum _ (fun z _ => i z),← integral_indicator_one m]
  apply integral_mono (integrable_finset_sum _ (fun z _ => i z)) (mark_int m h)
  intro r
  dsimp only
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mark_nonneg _ _) (b r)

variable {A : Type} [Fintype A] [DecidableEq A] [DecidableEq I]

def table (S : A → Set (E d)) (x z : E d) (k : A × A) :=
  cross (S k.1) (S k.2) (x-z)

theorem spatial_error (a : Packing p Q) (o : IsOpen Q) (h : volume Q ≠ ⊤)
    {S : A → Set (E d)} (s : ∀ b, S b ⊆ Q) (u : ∀ b, IsOpen (S b))
    {w : A → ℝ} {l : I → A} {r : ℝ} (hr : 0 ≤ r) (t : Balanced p w l r) (x : E d) :
    |cross (joined p (S ∘ l)) (joined p (S ∘ l)) x - score p (fun _ => w) (table S x)| ≤
      (Fintype.card (A × A):ℝ) * (r * volume.real Q) := by
  rw [joined_cross (S:=S ∘ l) a.disjoint (fun i => s (l i)) (fun i => u (l i)) h x]
  exact discrepancy hr t (H:=table S x)
    (fun z k => cross_mono (s k.1) (s k.2) o.measurableSet h _) (offset_envelope a o h x)

end Mosaic
