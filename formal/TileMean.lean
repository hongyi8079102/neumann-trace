import TileShift
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter
set_option maxHeartbeats 1600000
variable {d : ℕ} {A : Type} [Fintype A] {Q : Set (E d)}
  {S : A → Set (E d)} {w : A → ℝ}

def fill : ℝ := 12/25

structure Tiles (Q : Set (E d)) (S : A → Set (E d)) (w : A → ℝ) : Prop where
  law : Law w
  tile_open : IsOpen Q
  finite : volume Q ≠ ⊤
  inside : ∀ a, S a ⊆ Q
  opened : ∀ a, IsOpen (S a)
  marginal : ∀ᵐ r ∂volume, ∑ a, w a * mark (S a) r = fill * mark Q r

def sameTile (w : A → ℝ) (S : A → Set (E d)) (x : E d) :=
  ∑ a, w a * cross (S a) (S a) x

theorem same_zero (h : Tiles Q S w) :
    sameTile w S 0 = fill * volume.real Q := by
  have f (a) : Integrable (mark (S a)) :=
    mark_int (h.opened a).measurableSet (measure_ne_top_of_subset (h.inside a) h.finite)
  have e (a) : cross (S a) (S a) 0 = ∫ r, mark (S a) r :=
    (cross_zero (h.opened a).measurableSet).trans (integral_indicator_one (h.opened a).measurableSet).symm
  simp only [sameTile,e,← integral_const_mul]
  rw [← integral_finset_sum _ (fun a _ => (f a).const_mul _),integral_congr_ae h.marginal,
    integral_const_mul,mark,integral_indicator_one h.tile_open.measurableSet]

theorem distinct_tiles (h : Tiles Q S w) (x : E d) :
    (∑ a, ∑ b, (w a*w b) * cross (S a) (S b) x) = fill^2 * cross Q Q x := by
  let F := fun (a b : A) (r : E d) => (w a*w b) * (mark (S a) r * mark (S b) (r+x))
  have i (a b) : Integrable (F a b) :=
    (cross_int (h.opened a).measurableSet (h.opened b).measurableSet
      (measure_ne_top_of_subset (h.inside a) h.finite) x).const_mul _
  have e (a) : ∑ b, (w a*w b) * cross (S a) (S b) x = ∫ r, ∑ b, F a b r := by
    rw [integral_finset_sum _ (fun b _ => i a b)]
    simp only [cross,F,integral_const_mul]
  simp_rw [e]
  rw [← integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b)),
    cross,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.marginal,(measurePreserving_add_right volume x).quasiMeasurePreserving.ae
    h.marginal] with r u v
  have m (a b) : F a b r = (w a * mark (S a) r) * (w b * mark (S b) (r+x)) := by
    unfold F;ring
  simp_rw [m,← Finset.mul_sum,← Finset.sum_mul,u,v]
  ring

variable {I : Type} [Fintype I] {p : I → E d}
def outerBox (p : I → E d) (Q : Set (E d)) := joined p (fun _ => Q)

theorem outer_volume (a : separate p Q) (o : IsOpen Q) (h : volume Q ≠ ⊤) :
    volume.real (outerBox p Q) = Fintype.card I * volume.real Q := by
  rw [outerBox,joined_volume (S:=fun _ => Q) a (fun _ => Subset.rfl) (fun _ => o) h]
  simp

variable [DecidableEq I] [DecidableEq A]

theorem mean_score (a : separate p Q) (h : Tiles Q S w) (x : E d) :
    score p (fun _ => w) (table S x) =
      fill^2 * cross (outerBox p Q) (outerBox p Q) x +
        Fintype.card I * (sameTile w S x - fill^2 * cross Q Q x) := by
  let D := sameTile w S x - fill^2 * cross Q Q x
  have e (i j : I) :
      ∑ k, pairProb (fun _ => w) (i,j) k * table S x (delta p (i,j)) k =
        fill^2 * cross Q Q (x-delta p (i,j)) + if i = j then D else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases v : i = j
    · subst j
      simp [table,delta,pairProb,D,sameTile,ite_mul]
    · simpa only [pairProb,if_neg v,table,add_zero] using distinct_tiles h (x-delta p (i,j))
  rw [score,Fintype.sum_prod_type,outerBox,
    joined_cross (S:=fun _ => Q) a (fun _ => Subset.rfl) (fun _ => h.tile_open) h.finite x,
    Fintype.sum_prod_type]
  simp_rw [e,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [D,mul_sub]

end Mosaic
