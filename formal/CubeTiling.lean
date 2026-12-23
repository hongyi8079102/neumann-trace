import TileShift
noncomputable section
namespace Mosaic
open PlaneWave MeasureTheory Real Set Metric
open scoped Pointwise Classical
set_option maxHeartbeats 1700000
variable {d n : ℕ} {t : ℝ}

def cube (d : ℕ) (t : ℝ) : Set (E d) := {x | ∀ i, |x i| < t}
abbrev Grid (d n : ℕ) := Fin d → Fin n
def site (t : ℝ) (i : Grid d n) : E d := WithLp.toLp 2 fun j => 2*t*(i j : ℕ)

theorem cube_open (d : ℕ) (t : ℝ) : IsOpen (cube d t) := by
  rw [show cube d t = ⋂ i : Fin d, {x : E d | |x i| < t} by ext; simp [cube]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem cube_nonempty (ht : 0 < t) : (cube d t).Nonempty :=
  ⟨0,fun _ => by simpa using ht⟩

theorem cube_norm {x : E d} (hx : x ∈ cube d t) (ht : 0 < t) :
    ‖x‖ ≤ ((d:ℝ)+1)*t := by
  have a : ‖x‖^2 ≤ ∑ _i : Fin d, t^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    exact (Real.norm_eq_abs _).trans_le (hx i).le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  apply le_of_sq_le_sq _ (by positivity)
  exact a.trans (by rw [mul_pow];gcongr;nlinarith)

theorem cube_bounded (ht : 0 < t) : Bornology.IsBounded (cube d t) :=
  isBounded_iff_forall_norm_le.mpr ⟨_,fun _ hx => cube_norm hx ht⟩

theorem cube_mass (d : ℕ) (ht : 0 < t) : 0 < volume.real (cube d t) :=
  ENNReal.toReal_pos ((cube_open d t).measure_pos volume (cube_nonempty ht)).ne'
    (cube_bounded ht).measure_lt_top.ne

theorem cube_scale (d : ℕ) (ht : 0 < t) :
    volume.real (cube d t) = t^d * volume.real (cube d 1) := by
  have e : cube d t = t • cube d 1 := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    simp only [cube,mem_setOf,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos ht,
      inv_mul_lt_iff₀ ht,mul_one]
  rw [e,Measure.real,Measure.addHaar_smul_of_nonneg _ ht.le,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

def lattice (t : ℝ) (x : E d) := ∀ j, ∃ a : ℤ, x j = 2*t*a

theorem lattice_unique (ht : 0 < t) {x y z : E d} (a : lattice t y) (b : lattice t z)
    (u : x-y ∈ cube d t) (v : x-z ∈ cube d t) : y = z := by
  ext j
  obtain ⟨k,hk⟩ := a j
  obtain ⟨l,hl⟩ := b j
  have r := abs_lt.mp (u j)
  have s := abs_lt.mp (v j)
  simp only [PiLp.sub_apply,hk,hl] at r s
  have m : k = l := by
    by_contra ne
    have g : (1:ℝ) ≤ |(k:ℝ)-l| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
    have f := mul_le_mul_of_nonneg_left g (show 0 ≤ 2*t by positivity)
    rw [(show 2*t * |(k:ℝ)-l| = |2*t*((k:ℝ)-l)| by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*t)])] at f
    exact f.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [hk,hl,m]

theorem grid_pack (d n : ℕ) (ht : 0 < t) :
    Packing (site (d:=d) (n:=n) t) (cube d t) := by
  have a (i : Grid d n) : lattice t (site t i) := by
    intro j
    refine ⟨(i j : ℕ),?_⟩
    change 2*t*((i j : ℕ):ℝ) = _
    push_cast;rfl
  have b : Function.Injective (site (d:=d) (n:=n) t) := by
    intro i k h
    funext j
    have m : 2*t*((i j : ℕ):ℝ) = 2*t*((k j : ℕ):ℝ) := congrArg (fun x : E d => x j) h
    exact Fin.ext (by exact_mod_cast (mul_left_cancel₀ (by positivity : 2*t ≠ 0) m))
  have g (x) (h : x ∈ offsets (site (d:=d) (n:=n) t)) : lattice t x := by
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
    intro j
    obtain ⟨l,hl⟩ := a e.1 j
    obtain ⟨k,hk⟩ := a e.2 j
    refine ⟨k-l,?_⟩
    rw [delta,PiLp.sub_apply,hl,hk,Int.cast_sub];ring
  exact ⟨b,fun _ i j u v => b (lattice_unique ht (a i) (a j) u v),
    fun _ _ r _ s u v => lattice_unique ht (g _ r) (g _ s) u v⟩

end Mosaic
