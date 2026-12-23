import BallPolar
import GaussTilt
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Coercive Filter Topology
set_option maxHeartbeats 1700000
variable {d : ℕ} {c : ℝ}

def gPair (c : ℝ) (z : EP d) := gaussD d c ‖z.1-z.2‖

theorem gp_cont (d : ℕ) (c : ℝ) : Continuous (gPair (d:=d) c) := by
  unfold gPair gaussD;fun_prop

theorem gp_nonneg (hc : 0 < c) (z : EP d) : 0 ≤ gPair c z := by
  unfold gPair gaussD;positivity

theorem gp_row (hc : 0 < c) (x : E d) :
    (∫ y, gPair c (x,y) ∂freqVol d) ≤ 1 := by
  have e : (∫ y, gPair c (x,y)) = 1 := by
    have h (y : E d) : gPair c (x,y) = (c/π)^((d:ℝ)/2) * damp c (x-y) := by
      simp only [gPair,gaussD,damp,neg_mul]
    simp_rw [h]
    rw [integral_const_mul,integral_sub_left_eq_self,damp_mass hc,← mul_rpow (by positivity)
      (by positivity),show c/π*(π/c) = 1 by field_simp,one_rpow]
  have i : Integrable (fun y => gPair c (x,y)) := by
    by_contra n
    rw [integral_undef n] at e
    exact zero_ne_one e
  exact (setIntegral_le_integral i (Eventually.of_forall fun _ => gp_nonneg hc _)).trans_eq e

theorem gp_schur (hc : 0 < c) {g : E d → ℝ} (cg : Continuous g) :
    (∫ z, gPair c z * (g z.1*g z.2) ∂(freqVol d).prod (freqVol d)) ≤
      ∫ x, g x ^ 2 ∂freqVol d := by
  let F := fun z : EP d => gPair c z * g z.1 ^ 2
  let ν := (freqVol d).prod (freqVol d)
  haveI := freq_finite d
  have k := gp_cont d c
  have sw : Continuous (Prod.swap : EP d → EP d) := continuous_swap
  have i : Integrable F ν := pair_int (by unfold F;fun_prop)
  have s : (∫ z, F z.swap ∂ν) = ∫ z, F z ∂ν := integral_prod_swap F
  have a : (∫ z, F z ∂ν) ≤ ∫ x, g x ^ 2 ∂freqVol d := by
    rw [integral_prod _ i]
    apply integral_mono i.integral_prod_left (freq_int (cg.pow 2))
    intro x
    unfold F
    dsimp only
    rw [integral_mul_const]
    exact mul_le_of_le_one_left (sq_nonneg _) (gp_row hc x)
  have b : (∫ z, gPair c z * (g z.1*g z.2) ∂ν) ≤
      ∫ z, (F z + F z.swap)/2 ∂ν := by
    apply integral_mono (pair_int (by fun_prop)) (pair_int (by unfold F;fun_prop))
    intro z
    have w : gPair c z.swap = gPair c z := by simp only [gPair,Prod.fst_swap,Prod.snd_swap,norm_sub_rev z.2 z.1]
    unfold F
    dsimp only
    rw [w]
    simp only [Prod.fst_swap]
    linarith only [mul_nonneg (gp_nonneg hc z) (sq_nonneg (g z.1-g z.2))]
  rw [integral_div,integral_add i (pair_int (by unfold F;fun_prop)),s] at b
  change (∫ z, gPair c z * (g z.1*g z.2) ∂ν) ≤ _
  linarith only [a,b]

end PlaneWave
