import BlurForm
import LowerClosed

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter Upper
open scoped Topology
set_option maxHeartbeats 1200000

/-- The reference measure here is Lebesgue measure on the open ball. -/
def BallDensity {d : ℕ} (g : E d → ℝ) : Prop :=
  Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, 1 ≤ ‖x‖ → g x = 0) ∧
    (∫ x, g x ∂freqVol d) = 1

/-- Choose the heat time before the probability, including atomic probabilities. -/
theorem smooth_reduction (d : ℕ) [NeZero d] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ μ : Measure (E d), IsProbabilityMeasure μ →
      (∀ᵐ p ∂μ, ‖p‖ < 1) → softEnergy μ a ≤ 3 →
      ∃ g : E d → ℝ, BallDensity g ∧ densityEnergy g ≤ softEnergy μ a + ε := by
  have k := isCompact_closedBall (0:E d) 1
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((k.prod k).uniformContinuousOn_of_continuous (mode_cont d).continuousOn) (ε/2) (by positivity)
  have t : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have m := (noise_limit d).eventually (lt_mem_nhds (show 0 < π^((d:ℝ)/2) by positivity))
  have l := (noiseLoss_limit d).eventually (gt_mem_nhds (show (1:ℝ) < 1+ε/6 by linarith))
  obtain ⟨n,hn,hm,r,loss⟩ := ((eventually_gt_atTop 0).and
    (m.and ((t.eventually (gt_mem_nhds hδ)).and l))).exists
  have ht : 0 < heatTime n := by unfold heatTime; positivity
  refine ⟨heatTime n,ht,?_⟩
  intro μ hp s h
  refine ⟨smoothDensity n μ,⟨blur_continuous hn hm μ,
    fun x => integral_nonneg fun p => (blur_range hn hm p x).1,
    fun _ hx => smooth_outside hn s hx,smooth_unit hn hm s⟩,?_⟩
  have y := smooth_modes hn hm s (ε:=ε/2) fun x hx z hz a => u x hx z hz (a.trans r.le)
  have b : 0 ≤ pairHeat μ 1 (heatTime n) := by
    apply mul_nonneg (covScale_nonneg _) (integral_nonneg fun z => ?_)
    simp only [Pi.one_apply,one_mul]
    positivity
  have v : 12/25 * pairHeat μ 1 (heatTime n) ≤ 3 := by
    have f : 0 ≤ firstThree μ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (stripe_nonneg j) (heat_nonneg μ (rate_positive j))
    unfold softEnergy at h
    linarith only [f,h]
  unfold densityEnergy softEnergy
  linarith only [y,smooth_square hn hm s,mul_le_mul_of_nonneg_right loss.le b,
    mul_le_mul_of_nonneg_left v hε.le]

def DensityRadial : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (_ : 2 ≤ d),
    ∀ g : E d → ℝ, BallDensity g → densityEnergy g ≤ 4 →
      ∃ f : ℝ → ℝ, MemLp f 2 halfLine ∧ (∀ᵐ s ∂halfLine, 0 ≤ f s) ∧
        1-ε ≤ totalMass f ∧ totalEnergy f ≤ densityEnergy g + ε

theorem soft_of_density (r : DensityRadial) : SoftRadial := by
  intro ε h
  let η := min (ε/2) 1
  have hη : 0 < η := by unfold η; positivity
  have e : η ≤ ε/2 := min_le_left _ _
  obtain ⟨d,hd,q⟩ := r η hη
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨a,ha,b⟩ := smooth_reduction d hη
  refine ⟨d,hd,a,ha,?_⟩
  intro μ hp s w
  obtain ⟨g,hg,z⟩ := b μ hp s w
  obtain ⟨f,i,p,m,t⟩ := q g hg (by linarith [show η ≤ 1 from min_le_right _ _])
  exact ⟨f,i,p,by linarith,by linarith⟩

theorem trace_of_density (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (rad : DensityRadial) (num : witnessBound) : TraceClaim :=
  trace_of_upper geo (soft_of_density rad) num

end PlaneWave
