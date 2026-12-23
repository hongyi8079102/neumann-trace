import FreezeEnergy
import DensityTransfer
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Filter Topology
set_option maxHeartbeats 1900000

theorem density_projection {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ g : E d → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∫ x, g x ∂freqVol d) = 1 → densityEnergy g ≤ 4 →
      let f := shellProfile (depthField g)
      MemLp f 2 halfLine ∧ (∀ᵐ s ∂halfLine, 0 ≤ f s) ∧
        |1-totalMass f| ≤ ε ∧ totalEnergy f ≤ densityEnergy g + ε := by
  have h : 0 < ε/2 := by positivity
  filter_upwards [eventually_gt_atTop 32,halfLine_projection (B:=9) (by norm_num) h,
    freeze_limit.eventually (gt_mem_nhds h)] with d hd proj err
  haveI : NeZero d := ⟨by omega⟩
  intro g cg p m e
  have q : ballVol d * (∫ x, g x^2 ∂freqVol d) ≤ 9 := by
    unfold densityEnergy at e
    linarith only [density_positive p,e]
  have a := (field_norm hd cg).trans_le q
  obtain ⟨i,b,r,s⟩ := proj _ (field_cont hd cg) (field_pos p) (field_mem hd cg)
    a ((field_mass hd cg).trans m)
  have k : 0 ≤ freezeConstant * tiltStep d := by
    unfold freezeConstant modeError Coercive.weight lossK slopeK Coercive.Y tiltStep
    positivity
  have t := (mul_le_mul_of_nonneg_left q k).trans err.le
  have w : 0 ≤ massSq (shellSize (depthField g - radialPart (depthField g))) :=
    integral_nonneg fun _ => sq_nonneg _
  refine ⟨i,b,r.trans (by linarith),?_⟩
  linarith only [s,w,t,freeze_energy hd cg p]

theorem density_radial : DensityRadial := by
  intro ε he
  obtain ⟨d,hd,h⟩ := ((eventually_ge_atTop 2).and (density_projection he)).exists
  refine ⟨d,hd,?_⟩
  intro g hg e
  obtain ⟨i,p,m,t⟩ := h g hg.1 hg.2.1 hg.2.2.2 e
  exact ⟨_,i,p,by linarith only [(abs_le.mp m).2],t⟩

theorem trace_of_stripes (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (num : witnessBound) : TraceClaim :=
  trace_of_density geo density_radial num

end PlaneWave
