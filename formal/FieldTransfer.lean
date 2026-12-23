import FieldSamples
import Subcubes
import StripeAssembly
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Metric Filter
open scoped Classical
set_option maxHeartbeats 2300000
variable {d : ℕ}

theorem local_of_field (field : BinaryField d) : LocalPatterns d := by
  intro t η ht he
  let C := (d:ℝ)+1
  have hC : 0 < C := by unfold C;positivity
  have c := (isCompact_closedBall (0:E d) (2*(C*t))).uniformContinuousOn_of_continuous
    (joint_continuous d).continuousOn
  obtain ⟨δ,hδ,g⟩ := Metric.uniformContinuousOn_iff.mp c η he
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C*t/δ)
  have np : (0:ℝ) < n := (by positivity : 0 < 2*C*t/δ).trans hn
  let u := t/(n:ℝ)
  have hu : 0 < u := by unfold u;positivity
  have e : (n:ℝ)*u=t := mul_div_cancel₀ _ np.ne'
  have small : C*u + C*u < δ := by
    rw [← two_mul,← mul_assoc,show u=t/(n:ℝ) from rfl,← mul_div_assoc,div_lt_iff₀ np,mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hn
  let p := centers (d:=d) (n:=n) u
  have sub : outerBox p (cube d u) ⊆ cube d t := part_inside hu e
  refine sample_patterns field he (cube_open d t) (cube_bounded ht).measure_lt_top.ne
    (centers_sep d n hu) sub (partition_ae d hu ht e) ?_
  intro r x i j a b
  have bound {y z : E d} (hy : y ∈ cube d t) (hz : z ∈ cube d t) :
      y-z ∈ closedBall (0:E d) (2*(C*t)) := by
    rw [mem_closedBall,dist_zero_right,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (cube_norm hy ht) (cube_norm hz ht))
  have m (k : Grid d n) : p k ∈ cube d t :=
    sub ⟨k,by rw [sub_self];intro i;simpa using hu⟩
  have h := bound (sub (show r+x ∈ outerBox p (cube d u) from ⟨j,b⟩))
    (sub (show r ∈ outerBox p (cube d u) from ⟨i,a⟩))
  rw [add_sub_cancel_left] at h
  rw [← Real.dist_eq]
  apply le_of_lt
  refine g _ (bound (m j) (m i)) _ h ?_
  rw [dist_eq_norm,show p j - p i - x = (r-p i) - (r+x-p j) by abel]
  exact (norm_sub_le _ _).trans_lt ((add_le_add (cube_norm a hu) (cube_norm b hu)).trans_lt small)

theorem stripes_of_field (hd : 2 ≤ d) (field : BinaryField d)
    (compact : RellichPieces d) : Nonempty (Stripes d) :=
  stripes_of_local hd (local_of_field field) compact

theorem trace_of_field (field : ∀ d, 2 ≤ d → BinaryField d)
    (compact : ∀ d, 2 ≤ d → RellichPieces d) (num : Upper.witnessBound) :
    TraceClaim :=
  trace_of_local (fun d hd => local_of_field (field d hd)) compact num

end Mosaic
