import HeatKernel
import HeatLimits
import Steps
import Heat

noncomputable section
namespace PlaneWave
open MeasureTheory Real Filter Topology
set_option maxHeartbeats 1800000
variable {d : ℕ} {Ω : Set (E d)} {lam a : ℝ}

def energyMean (F : (E d → ℝ) → E d → ℝ) (g : E d → ℝ) (lam s : ℝ) :=
  ∫ z, F g z ∂noise d lam (2*s)

theorem corr_zero (Ω : Set (E d)) (lam a : ℝ) :
    dampedCorr Ω lam a 0 = volume.real Ω * moment Ω lam a 0 := by
  simp [dampedCorr,angle,moment,term]

theorem heat_deficit (ho : IsOpen Ω) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (hl : 0 < lam) (ha : 0 < a) :
    (∫ x, Heat.D (heatProfile Ω lam a x)) = volume.real Ω * (1-moment Ω lam a 0) := by
  obtain ⟨p,m⟩ := blur_mass (noise d lam a) (indicator_profile ho.measurableSet hf)
  rw [integral_indicator_one ho.measurableSet] at m
  have k := corr_pair p p 0 0
  simp only [add_zero,sub_zero] at k
  have e (x : ℝ) : Heat.D x = x-x*x := by unfold Heat.D; ring
  simp_rw [e]
  unfold heatProfile
  rw [integral_sub p.integ k.1,m,k.2,← heatProfile,heat_corr ho h0 hf hl ha,corr_zero]
  ring

theorem avg_shift (ho : IsOpen Ω) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (hl : 0 < lam) (ha : 0 < a) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    let g := heatProfile Ω lam a
    Integrable (fun z => firstEnergy g (t • z)) (noise d lam (2*s)) ∧
    (∫ z, firstEnergy g (t • z) ∂noise d lam (2*s)) =
      2*volume.real Ω * (moment Ω lam a 0 - moment Ω lam (a+s*t^2) 0) := by
  haveI := spectrum_probability Ω ho.measurableSet h0 hf (fourier_overlap Ω ho h0 hf)
  have p : Profile (heatProfile Ω lam a) :=
    (blur_mass _ (indicator_profile ho.measurableSet hf)).1
  have i := corr_integrable p (noise d lam (2*s)) t
  have h := damped_average Ω hl ha.le (show 0 ≤ 2*s by positivity) 0 t
  simp only [zero_add,show 2*s*t^2/2 = s*t^2 by ring,corr_zero] at h
  dsimp only
  simp_rw [step_first p]
  refine ⟨((integrable_const _).sub i).const_mul 2, ?_⟩
  rw [integral_const_mul,integral_sub (integrable_const _) i]
  simp_rw [heat_corr ho h0 hf hl ha]
  rw [h,corr_zero]
  simp; ring

theorem first_limit (ho : IsOpen Ω) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (hl : 0 < lam) (ha : 0 < a) :
    Tendsto (fun s => energyMean firstEnergy (heatProfile Ω lam a) lam s / (2*s))
      (𝓝[>] 0) (𝓝 (volume.real Ω * moment Ω lam a 1)) := by
  haveI := spectrum_probability Ω ho.measurableSet h0 hf (fourier_overlap Ω ho h0 hf)
  apply ((loss_limit Ω hl ha).const_mul (volume.real Ω)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e := (avg_shift ho h0 hf hl ha (s:=s) hs 1).2
  simp only [one_smul,one_pow,mul_one] at e
  unfold energyMean
  rw [e]
  ring

theorem second_limit (ho : IsOpen Ω) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (hl : 0 < lam) (ha : 0 < a) :
    Tendsto (fun s => energyMean secondEnergy (heatProfile Ω lam a) lam s / (12*s^2))
      (𝓝[>] 0) (𝓝 (volume.real Ω * moment Ω lam a 2)) := by
  haveI := spectrum_probability Ω ho.measurableSet h0 hf (fourier_overlap Ω ho h0 hf)
  have p : Profile (heatProfile Ω lam a) :=
    (blur_mass _ (indicator_profile ho.measurableSet hf)).1
  apply ((curvature_limit Ω hl ha).const_mul (volume.real Ω)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨i,b⟩ := avg_shift ho h0 hf hl ha (s:=s) hs 1
  obtain ⟨j,c⟩ := avg_shift ho h0 hf hl ha (s:=s) hs 2
  simp only [one_smul,one_pow,mul_one] at i b
  rw [show s*(2:ℝ)^2 = 4*s by ring] at c
  unfold energyMean
  simp_rw [step_second p]
  rw [integral_sub (i.const_mul 4) j,integral_const_mul,b,c]
  ring
end PlaneWave
