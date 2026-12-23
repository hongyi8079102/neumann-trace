import Weak
import MinMax

noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped ContDiff Pointwise
variable {d n : ℕ} {Ω : Set (E d)} {R : ℝ}
set_option maxHeartbeats 1400000

theorem energy_state (hb : Bornology.IsBounded Ω) (R : ℝ) {f : E d → ℂ}
    (hf : ContDiff ℝ ∞ f) (u : State Ω) (g : Fin d → State Ω)
    (hu : u =ᵐ[volume.restrict Ω] f)
    (hg : ∀ j, g j =ᵐ[volume.restrict Ω] fun x => partialD f x j) :
    energyAt Ω R f = R^2 * ‖u‖^2 - dirichlet g := by
  have i (j : Fin d) : Integrable (fun x => ‖partialD f x j‖^2) (volume.restrict Ω) :=
    bounded_sq hb (partial_cont hf j)
  unfold energyAt dirichlet
  simp_rw [Complex.normSq_eq_norm_sq,state_norm _ hu,fun j => state_norm _ (hg j)]
  rw [integral_sub ((bounded_sq hb hf.continuous).const_mul _)
    (integrable_finset_sum _ (fun j _ => i j)),integral_const_mul,
    integral_finset_sum _ (fun j _ => i j)]

theorem smooth_count (a : Admissible Ω) (hr : 0 < R) (hn : 0 < n)
    (T : Coeff n →ₗ[ℂ] (E d → ℂ)) (h : ∀ z, ContDiff ℝ ∞ (T z))
    (p : ∀ z, z ≠ 0 → 0 < energyAt Ω R (T z)) :
    n ≤ neumannCount Ω R := by
  have hb := a.2.2.1
  let U := stateMap hb T (fun z => (h z).continuous)
  let G (j : Fin d) := stateMap hb (partialMap T h j) (fun z => partial_cont (h z) j)
  have hu (z) : U z =ᵐ[volume.restrict Ω] T z :=
    (bounded_L2 hb (h z).continuous).coeFn_toLp
  have hg (z) (j) : G j z =ᵐ[volume.restrict Ω] fun x => partialD (T z) x j :=
    (bounded_L2 hb (partial_cont (h z) j)).coeFn_toLp
  have pos (z) (hz : z ≠ 0) : dirichlet (fun j => G j z) < R^2 * ‖U z‖^2 :=
    sub_pos.mp ((energy_state hb R (h z) (U z) _ (hu z) (hg z)) ▸ p z hz)
  obtain ⟨b,hb',r⟩ := uniform_bound hn U G
    (fun z => smooth_weak (h z) (U z) _ (hu z) (hg z)) pos
  exact count_bound a.2.2.2 hr hb' r

def HeatEstimate (Ω : Set (E d)) : Prop :=
  8/9 * (heatMoment Ω 1)^2 ≤ (1-heatMoment Ω 0)*heatMoment Ω 2

def LensEstimate (d : ℕ) : Prop :=
  ∀ ξ : E d, ‖ξ‖ < 2*radius d →
    lensRatio weight (ballVol d) ξ < 5000/3617 * envelope ξ

theorem count_of_estimates (hd : 2 ≤ d) (a : Admissible Ω) (hr : 0 < R)
    (heat : HeatEstimate (R • Ω)) (inside : LensEstimate d) :
    3617/5000 * (weyl Ω * R^d) < (neumannCount Ω R : ℝ) := by
  obtain ⟨m,T,hm,c,p⟩ := trials_at hd Ω a.1 a.2.1 a.2.2.1.measure_lt_top.ne R hr heat inside
  have hn : 0 < (m : ℝ) := lt_of_le_of_lt (by unfold weyl ballVol scale; positivity) hm
  exact hm.trans_le (Nat.cast_le.mpr (smooth_count a hr (by exact_mod_cast hn) T c p))

theorem counting_reduction
    (heat : ∀ (d : ℕ), 2 ≤ d → ∀ Ω : Set (E d), Admissible Ω →
      ∀ R : ℝ, 0 < R → HeatEstimate (R • Ω))
    (inside : ∀ d, 2 ≤ d → LensEstimate d) : CountingClaim :=
  fun d hd Ω a R hr => count_of_estimates hd a hr (heat d hd Ω a R hr) (inside d hd)
end PlaneWave
