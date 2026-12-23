import CubeTiling
import TileMean
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Metric
open scoped Classical
set_option maxHeartbeats 1800000
variable {d n : ℕ} {t : ℝ}

def bigBox (d n : ℕ) (t : ℝ) := outerBox (site (d:=d) (n:=n) t) (cube d t)
def spanR (d n : ℕ) (t : ℝ) := 8*((d:ℝ)+1)*n*t
def ratioBound (d : ℕ) := (16*((d:ℝ)+1))^d * (2/fill)

theorem cube_in [NeZero n] : cube d t ⊆ bigBox d n t := by
  intro x hx
  have a : site t (fun _ => 0 : Grid d n) = 0 := by ext;simp [site]
  exact ⟨fun _ => 0,by simpa only [a,sub_zero] using hx⟩

theorem box_in (hn : 0 < n) (ht : 0 < t) : bigBox d n t ⊆ cube d (3*n*t) := by
  rintro x ⟨i,hi⟩ j
  have a := abs_lt.mp (hi j)
  change -t < x j - 2*t*((i j:ℕ):ℝ) ∧ x j - 2*t*((i j:ℕ):ℝ) < t at a
  have b : ((i j:ℕ):ℝ) < n := by exact_mod_cast (i j).isLt
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_lt]
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (i j:ℕ)]

theorem box_fits (hn : 0 < n) (ht : 0 < t) : fits (bigBox d n t) (spanR d n t) := by
  intro x hx y hy
  have m := box_in (d:=d) hn ht
  have a : 0 < 3*(n:ℝ)*t := by positivity
  refine (norm_sub_le _ _).trans_lt ((add_le_add (cube_norm (m hx) a) (cube_norm (m hy) a)).trans_lt ?_)
  unfold spanR
  linarith only [show 0 < ((d:ℝ)+1)*n*t by positivity]

theorem ball_ratio {D : Set (E d)} (hn : 0 < n) (ht : 0 < t)
    (g : fill/2 * volume.real (bigBox d n t) ≤ volume.real D) :
    volume.real (ball (0:E d) (2*spanR d n t)) ≤ ratioBound d * volume.real D := by
  have a : 0 < 2*spanR d n t := by unfold spanR;positivity
  have sub : ball (0:E d) (2*spanR d n t) ⊆ cube d (2*spanR d n t) := by
    intro x hx i
    rw [mem_ball_zero_iff] at hx
    exact (Real.norm_eq_abs _).symm.trans_lt ((PiLp.norm_apply_le x i).trans_lt hx)
  refine (measureReal_mono sub (cube_bounded a).measure_lt_top.ne).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (show 0 ≤ ratioBound d by
    unfold ratioBound fill;positivity))
  rw [cube_scale d a,bigBox,outer_volume (grid_pack d n ht).disjoint (cube_open _ _)
    (cube_bounded ht).measure_lt_top.ne,cube_scale d ht]
  simp only [Grid,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  unfold ratioBound spanR fill
  rw [show 2*(8*((d:ℝ)+1)*n*t) = 16*((d:ℝ)+1)*n*t by ring,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end Mosaic
