import LocalEnergy
import Energies

noncomputable section
namespace PlaneWave
open MeasureTheory Filter Topology
set_option maxHeartbeats 2400000
variable {d : ℕ} {Ω : Set (E d)} {lam a : ℝ}

theorem integrated_mean (ho : IsOpen Ω) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (hl : 0 < lam) (ha : 0 < a) (b t : ℝ) :
    let f := heatProfile Ω lam a
    let s := t^2/2
    let V := volume.real Ω
    Integrable (fun z => integrated f b t (t • z)) (noise d lam 1) ∧
    (∫ z, integrated f b t (t • z) ∂noise d lam 1) =
      9/8/t^4 * (4*(2*V*(moment Ω lam a 0-moment Ω lam (a+s) 0)) -
        2*V*(moment Ω lam a 0-moment Ω lam (a+4*s) 0)) -
      6*b/(4*t^2) * (2*V*(moment Ω lam a 0-moment Ω lam (a+4*s) 0)) +
      9*b^2 * (V*(1-moment Ω lam a 0) + (2*V*(moment Ω lam a 0-moment Ω lam (a+s) 0))/3) := by
  have p : Profile (heatProfile Ω lam a) :=
    (blur_mass _ (indicator_profile ho.measurableSet hf)).1
  obtain ⟨i,u⟩ := avg_shift ho h0 hf hl ha (show (0:ℝ)<1/2 by norm_num) t
  obtain ⟨j,v⟩ := avg_shift ho h0 hf hl ha (show (0:ℝ)<1/2 by norm_num) (2*t)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at i u j v
  rw [show 1/2*t^2 = t^2/2 by ring] at u
  rw [show 1/2*(2*t)^2 = 4*(t^2/2) by ring] at v
  have k := ((i.const_mul 4).sub j).const_mul (9/8/t^4)
  have m := j.const_mul (6*b/(4*t^2))
  have r := ((integrable_const (μ:=noise d lam 1) (deficitMass (heatProfile Ω lam a))).add
    (i.div_const 3)).const_mul (9*b^2)
  dsimp only [integrated]
  simp_rw [step_second p,smul_smul]
  refine ⟨(k.sub m).add r,?_⟩
  erw [integral_add (k.sub m) r]
  simp only [Pi.sub_apply]
  erw [integral_sub k m]
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,integral_sub (i.const_mul 4) j,
    integral_const_mul,integral_add (integrable_const _) (i.div_const 3),integral_div,u,v]
  simp [deficitMass,heat_deficit ho h0 hf hl ha]

theorem mean_limit (ho : IsOpen Ω) (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤)
    (hl : 0 < lam) (ha : 0 < a) (b : ℝ) :
    let V := volume.real Ω
    Tendsto (fun n => ∫ z, integrated (heatProfile Ω lam a) b (width n) (width n • z)
      ∂noise d lam 1) atTop
      (𝓝 (27/8*V*moment Ω lam a 2 - 6*b*V*moment Ω lam a 1 +
        9*b^2*(V*(1-moment Ω lam a 0)))) := by
  intro V
  haveI := spectrum_probability Ω ho.measurableSet h0 hf (fourier_overlap Ω ho h0 hf)
  let s := fun n => (width n)^2/2
  have w : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have u : Tendsto s atTop (𝓝 0) := by simpa [s] using (w.pow 2).div_const 2
  have h : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨u,Eventually.of_forall fun n => show 0 < s n by unfold s width; positivity⟩
  have j : Tendsto (fun n => 4*s n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using u.const_mul 4,Eventually.of_forall fun n =>
      show 0 < 4*s n by unfold s width; positivity⟩
  have k := (loss_limit Ω hl ha).comp j
  have l := (curvature_limit Ω hl ha).comp h
  have q := ((u.mul ((loss_limit Ω hl ha).comp h)).const_mul (2*V)).div_const 3
  have m := (((l.const_mul (27/8*V)).sub (k.const_mul (6*b*V))).add
    ((q.const_add (V*(1-moment Ω lam a 0))).const_mul (9*b^2)))
  simp only [zero_mul,mul_zero,zero_div,add_zero] at m
  apply m.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [(integrated_mean ho h0 hf hl ha b (width n)).2]
  simp only [Function.comp_apply,s,V]
  have hp : 0 < width n := by unfold width; positivity
  field_simp
  ring
end PlaneWave
