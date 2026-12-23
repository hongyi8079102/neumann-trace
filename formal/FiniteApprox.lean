import CellSpan
import Poincare
noncomputable section
namespace Rellich
open PlaneWave Mosaic MeasureTheory Set Metric Filter
open scoped Classical Topology
set_option maxHeartbeats 1700000
variable {d : ℕ} {V : Set (E d)} {M δ : ℝ} {I : Type} [Fintype I]

theorem approximate (A : Mesh V δ I) (h : Bornology.IsBounded V)
    {u : State V} (hu : u ∈ energyBall V M) :
    ∃ v ∈ Submodule.span ℂ (range (basisCell A h)),
      ‖u-v‖^2 ≤ 4*2^d*δ^2*max M 0 := by
  obtain ⟨g,a,b⟩ := hu
  choose c k using fun i => poincare (h.subset (A.sub i)) (A.op i) (A.convex i)
    (A.small i) (part_weak (A.sub i) a)
  refine ⟨∑ j, c j • basisCell A h j,Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))),?_⟩
  have e : dirichlet g ≤ max M 0 := (le_add_of_nonneg_left (sq_nonneg ‖u‖)).trans
    (b.trans (le_max_left _ _))
  rw [split_norm A]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => (cell_error A h c u i).le.trans (k i)).trans ?_
  rw [← Finset.mul_sum,split_energy]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem small_scale (d : ℕ) (M : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 4*2^d*δ^2*max M 0 < ε^2 := by
  have l : Tendsto (fun r : ℝ => 4*2^d*r^2*max M 0) (𝓝[>] 0) (𝓝 0) := by
    have k : Continuous (fun r : ℝ => 4*2^d*r^2*max M 0) := by fun_prop
    simpa using (k.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have q : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (q.and (l.eventually (gt_mem_nhds (pow_pos p 2)))).exists

theorem energy_totallyBounded (h : Bornology.IsBounded V) (o : IsOpen V)
    (c : Convex ℝ V) (M : ℝ) : TotallyBounded (energyBall V M) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε p
  obtain ⟨δ,q,b⟩ := small_scale d M (half_pos p)
  obtain ⟨n,⟨A⟩⟩ := mesh_exists h o c q
  let W := Submodule.span ℂ (range (basisCell A h))
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range _)
  haveI : ProperSpace W := FiniteDimensional.proper ℂ W
  let R := Real.sqrt (max M 0) + ε
  have t := (isCompact_closedBall (0:W) R).image W.subtypeL.continuous
  obtain ⟨S,s,k⟩ := Metric.totallyBounded_iff.mp t.totallyBounded (ε/2) (half_pos p)
  refine ⟨S,s,?_⟩
  intro u hu
  obtain ⟨v,hv,e⟩ := approximate A h hu
  have l : ‖u-v‖ < ε/2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (e.trans_lt b)
  have j : ‖u‖ ≤ Real.sqrt (max M 0) := by
    obtain ⟨g,_,a⟩ := hu
    have ng : 0 ≤ dirichlet g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right ng).trans (a.trans (le_max_left _ _)))
  have z : (⟨v,hv⟩ : W) ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    change ‖v‖ ≤ _
    have z := norm_sub_le u (u-v)
    rw [sub_sub_cancel] at z
    exact z.trans (add_le_add j (by linarith))
  obtain ⟨w,hw⟩ := mem_iUnion.mp (k (show v ∈ W.subtypeL '' closedBall 0 R from ⟨_,z,rfl⟩))
  obtain ⟨wS,hw⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨wS,mem_ball.mpr ((dist_triangle u v w).trans_lt ?_)⟩⟩
  rw [dist_eq_norm_sub u v]
  linarith only [l,mem_ball.mp hw]

end Rellich
