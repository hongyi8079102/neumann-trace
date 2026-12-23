import Blur
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1500000
variable {d : ℕ} {V : Set (E d)}

def kernel (d n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨1/((n:ℝ)+1),2*(1/((n:ℝ)+1)),by positivity,by linarith [show (0:ℝ)<1/((n:ℝ)+1) by positivity]⟩

theorem shrinking (d : ℕ) : Tendsto (fun n => (kernel d n).rOut) atTop (𝓝 0) := by
  simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)

theorem blur_limit (h : Bornology.IsBounded V) (m : MeasurableSet V) (u : State V) :
    ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => blur (kernel d n) u x) atTop (𝓝 (u x)) := by
  have l := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=kernel d) (K:=2) (shrinking d) (Eventually.of_forall fun _ => le_rfl)
    (extend_int u h m).locallyIntegrable
  filter_upwards [ae_restrict_of_ae l,ae_restrict_mem m] with x hx hV
  rw [show extend u x = u x from indicator_of_mem hV _] at hx
  exact hx

theorem inner_balls (o : IsOpen V) (c : Convex ℝ V) {x y : E d} (hx : x ∈ V) (hy : y ∈ V) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, closedBall (path x y t) (kernel d n).rOut ⊆ V := by
  obtain ⟨r,hr,a⟩ := isOpen_iff.mp o x hx
  obtain ⟨s,hs,b⟩ := isOpen_iff.mp o y hy
  filter_upwards [(shrinking d).eventually (gt_mem_nhds (lt_min hr hs))] with n hn
  intro t ht z hz
  let w := z - path x y t
  have hw : ‖w‖ < min r s := by
    rw [mem_closedBall,dist_eq_norm_sub] at hz
    exact hz.trans_lt hn
  have k := c (a (show x+w ∈ ball x r by simpa [mem_ball,dist_eq_norm_sub] using (lt_min_iff.mp hw).1))
    (b (show y+w ∈ ball y s by simpa [mem_ball,dist_eq_norm_sub] using (lt_min_iff.mp hw).2))
    (show 0 ≤ 1-t/2 by linarith [ht.2]) (show 0 ≤ t/2 by linarith [ht.1]) (by ring)
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul,← path_eq] at k
  simpa [w] using k

theorem derivative_sq (L : E d →L[ℝ] ℂ) (v : E d) :
    ‖L v‖^2 ≤ ‖v‖^2 * ∑ j : Fin d, ‖L (EuclideanSpace.single j 1)‖^2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have e : (∑ j, v j • L (b j)) = L v := by
    have g := congrArg L (b.sum_repr v)
    rw [map_sum] at g
    simp only [map_smul] at g
    exact g
  have l := norm_sum_le (Finset.univ : Finset (Fin d)) (fun j => v j • L (b j))
  rw [e] at l
  simp only [norm_smul] at l
  have k := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖L (b j)‖)
  rw [← EuclideanSpace.norm_sq_eq v] at k
  have t := (pow_le_pow_left₀ (norm_nonneg (L v)) l 2).trans k
  simpa only [b,EuclideanSpace.basisFun_apply] using t

end Rellich
