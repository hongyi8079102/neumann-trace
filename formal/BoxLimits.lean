import CubeTiling
import LocalLaw
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter Topology
open scoped Classical
set_option maxHeartbeats 1800000
variable {d : ℕ} {t : ℝ} {Q : Set (E d)}

theorem retained (x : E d) (ht : ‖x‖ < t) :
    ((t-‖x‖)/t)^d ≤ covariogram (cube d t) x := by
  have u := sub_pos.mpr ht
  have p := (norm_nonneg x).trans_lt ht
  have q := (cube_open d t).measurableSet
  have k : volume (cube d t) ≠ ⊤ := (cube_bounded p).measure_lt_top.ne
  rw [cross_cov q,le_div_iff₀ (cube_mass _ p),cube_scale d p,div_pow,div_mul_eq_mul_div]
  have a : ((t-‖x‖)^d * (t^d * volume.real (cube d 1)))/t^d = volume.real (cube d (t-‖x‖)) := by
    rw [cube_scale d u];field_simp;ring
  rw [a,← integral_indicator_one (cube_open d _).measurableSet]
  apply integral_mono_of_nonneg (Eventually.of_forall fun r => mark_nonneg _ r)
    (cross_int q q k x)
  filter_upwards with r
  by_cases b : r ∈ cube d (t-‖x‖)
  · have m : r ∈ cube d t := fun i => (b i).trans_le (sub_le_self _ (norm_nonneg x))
    have n : r+x ∈ cube d t := by
      intro i
      have e := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at e
      rw [PiLp.add_apply]
      exact (abs_add_le _ _).trans_lt (by linarith [b i])
    simp [mark,b,m,n]
  · simp only [mark,indicator_of_notMem b]
    exact mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _)

theorem cube_limit {t : ℕ → ℝ} (lt : Tendsto t atTop atTop) (x : E d) :
    Tendsto (fun n => covariogram (cube d (t n)) x) atTop (𝓝 1) := by
  have r := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=‖x‖)).div_atTop lt)).pow d
  simp only [sub_zero,one_pow] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' r tendsto_const_nhds ?_ ?_
  · filter_upwards [lt.eventually (eventually_gt_atTop ‖x‖)] with n h
    have a := retained x h
    rw [sub_div,div_self ((norm_nonneg x).trans_lt h).ne'] at a
    exact a
  · filter_upwards [lt.eventually (eventually_gt_atTop 0)] with n h
    have q := cube_open d (t n)
    rw [cross_cov q.measurableSet,div_le_iff₀ (cube_mass _ h),one_mul]
    exact (le_abs_self _).trans (cross_le q (cube_bounded h).measure_lt_top.ne _)

theorem outer_lower {I : Type} [Fintype I] [Nonempty I] {p : I → E d}
    (s : separate p Q) (o : IsOpen Q) (h : volume Q ≠ ⊤) (a : 0 < volume.real Q) (x : E d) :
    covariogram Q x ≤ covariogram (outerBox p Q) x := by
  have w : IsOpen (outerBox p Q) := joined_open fun _ => o
  rw [cross_cov o.measurableSet,cross_cov w.measurableSet,outer_volume s o h,
    le_div_iff₀ (by positivity),mul_comm (Fintype.card I:ℝ),← mul_assoc,div_mul_cancel₀ _ a.ne',
    outerBox,joined_cross (S:=fun _ => Q) s (fun _ => Subset.rfl) (fun _ => o) h,
    Fintype.sum_prod_type]
  have e : cross Q Q x * Fintype.card I = ∑ _ : I, cross Q Q x := by simp [mul_comm]
  rw [e]
  apply Finset.sum_le_sum
  intro i _
  have p0 (j : I) : 0 ≤ cross Q Q (x-delta p (i,j)) :=
    integral_nonneg fun _ => mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _)
  simpa only [delta,sub_self,sub_zero] using Finset.single_le_sum
    (s:=Finset.univ) (f:=fun j => cross Q Q (x-delta p (i,j)))
    (fun j _ => p0 j) (Finset.mem_univ i)

end Mosaic
