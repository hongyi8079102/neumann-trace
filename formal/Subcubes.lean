import BoxGeometry
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Metric Filter
open scoped Classical
set_option maxHeartbeats 1700000
variable {d n : ℕ} {t u : ℝ}

def centers (u : ℝ) (i : Grid d n) : E d :=
  site u i - WithLp.toLp 2 (fun _ => (n:ℝ)*u-u)

theorem centers_sep (d n : ℕ) (hu : 0 < u) :
    separate (centers (d:=d) (n:=n) u) (cube d u) := by
  intro x i j a b
  unfold centers at a b
  rw [sub_sub_eq_add_sub] at a b
  exact (grid_pack d n hu).disjoint _ _ _ a b

theorem part_inside (hu : 0 < u) (e : (n:ℝ)*u=t) :
    outerBox (centers (d:=d) (n:=n) u) (cube d u) ⊆ cube d t := by
  rintro x ⟨i,h⟩ j
  have a := abs_lt.mp (h j)
  change -u < x j - (2*u*((i j:ℕ):ℝ) - (n*u-u)) ∧
    x j - (2*u*((i j:ℕ):ℝ) - (n*u-u)) < u at a
  have b : ((i j:ℕ):ℝ)+1 ≤ n := by exact_mod_cast (i j).isLt
  rw [abs_lt]
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (i j:ℕ)]

theorem partition_ae (d : ℕ) (hu : 0 < u) (ht : 0 < t) (e : (n:ℝ)*u=t) :
    outerBox (centers (d:=d) (n:=n) u) (cube d u) =ᵐ[volume] cube d t := by
  have sub := part_inside (d:=d) hu e
  have fin : volume (cube d t) ≠ ⊤ := (cube_bounded ht).measure_lt_top.ne
  refine ae_eq_of_subset_of_measure_ge sub ?_
    (joined_open (fun _ => cube_open _ _)).measurableSet.nullMeasurableSet fin
  apply (ENNReal.toReal_le_toReal fin (measure_ne_top_of_subset sub fin)).mp
  change volume.real _ ≤ volume.real _
  rw [outer_volume (centers_sep d n hu) (cube_open _ _) (cube_bounded hu).measure_lt_top.ne,
    cube_scale d ht,cube_scale d hu,← e,mul_pow]
  simp only [Grid,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_assoc,le_refl]

end Mosaic
