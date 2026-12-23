import StripeStage
import BoxLimits
import RadialClosed
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter Topology
open scoped Classical
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem stripes_of_local (hd : 2 ≤ d) (patterns : LocalPatterns d)
    (compact : RellichPieces d) : Nonempty (Stripes d) := by
  let t (k : ℕ) := (k:ℝ)+1
  let η (k : ℕ) := (fill/2)/t k
  have ht (k) : 0 < t k := by unfold t;positivity
  have hf : 0 < fill := by unfold fill;norm_num
  have he (k) : 0 < η k := div_pos (by positivity) (ht k)
  have hu (k) : η k ≤ fill/2 := div_le_self (by positivity) (by unfold t;simp)
  choose n D hn dom box sub vol err using
    (fun k => stage hd patterns compact (ht k) (he k) (hu k))
  have lt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have b (k) := box_fits (d:=d) (hn k) (ht k)
  refine ⟨⟨D,fun k => bigBox d (n k) (t k),fun k => cube d (t k),
    fun k => spanR d (n k) (t k),ratioBound d,by unfold ratioBound;positivity,
    dom,box,fun k => ⟨cube_open _ _,cube_nonempty (ht k),cube_bounded (ht k),
      compact _ (cube_bounded (ht k)) (cube_pieces _ _)⟩,
    fun k x hx y hy => b k x (sub k hx) y (sub k hy),b,?_,
    fun k => ball_ratio (hn k) (ht k) (vol k),?_,cube_limit lt,?_⟩⟩
  · intro k x hx y hy
    letI : NeZero (n k) := ⟨(hn k).ne'⟩
    exact b k x (cube_in hx) y (cube_in hy)
  · intro x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (cube_limit lt x) tendsto_const_nhds
      (fun k => ?_) (fun k => (cov_range (box k) x).2)
    letI : NeZero (n k) := ⟨(hn k).ne'⟩
    exact outer_lower (grid_pack d (n k) (ht k)).disjoint (cube_open _ _)
      (cube_bounded (ht k)).measure_lt_top.ne (cube_mass _ (ht k)) x
  · intro δ hδ
    have r : Tendsto (fun k => 3*η k/fill) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_div] using
        (((tendsto_const_nhds (x:=fill/2)).div_atTop lt).const_mul 3).div_const fill
    filter_upwards [r.eventually (gt_mem_nhds hδ)] with k h
    exact fun x => (err k x).trans (le_of_lt h)

theorem trace_of_local (patterns : ∀ d, 2 ≤ d → LocalPatterns d)
    (compact : ∀ d, 2 ≤ d → RellichPieces d) (num : Upper.witnessBound) :
    TraceClaim :=
  trace_of_stripes (fun d hd => stripes_of_local hd (patterns d hd) (compact d hd)) num

end Mosaic
