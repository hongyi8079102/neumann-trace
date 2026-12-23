import BallSchur
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Coercive Filter Topology
set_option maxHeartbeats 1900000
variable {d : ℕ}

def staticK (y : ℝ) (z : EP d) := K (floorS (side z.1)) (floorS (side z.2)) y
def rawMode (y : ℝ) (z : EP d) := clipK z * gPair (shellRate d y) z
def staticMode (y : ℝ) (z : EP d) := staticK y z * gPair (shellRate d y) z
def pairCost (g : E d → ℝ) (k : EP d → ℝ) :=
  ∫ z, k z * (g z.1 * g z.2) ∂(freqVol d).prod (freqVol d)

theorem static_cont (d : ℕ) (y : ℝ) : Continuous (staticMode (d:=d) y) := by
  apply Continuous.mul _ (gp_cont d _)
  unfold staticK K floorS side deficit
  fun_prop (disch := intros; exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<4)
    (floor_pos _)) (floor_pos _)).ne')

theorem raw_cont (d : ℕ) (y : ℝ) : Continuous (rawMode (d:=d) y) :=
  clipped_cont.mul (gp_cont d _)

theorem static_pos {y : ℝ} (hy : 0 < y) (z : EP d) (hd : 0 < d) : 0 ≤ staticMode y z :=
  mul_nonneg (zero_le_one.trans (atleast (floor_pos _) (floor_pos _) hy.le))
    (gp_nonneg (by unfold shellRate;positivity) _)

theorem freeze_point (hd : 0 < d) {y : ℝ} (hy : 0 < y) (z : EP d) :
    staticMode y z ≤ rawMode y z + lossK y * tiltStep d *
      gPair ((1+tiltStep d)*shellRate d y) z := by
  have h := K_freeze (s:=floorS (side z.1)) (t:=floorS (side z.2)) (le_max_left _ _)
    (le_max_left _ _) hy (show 0 ≤ sep z.1 z.2 by unfold sep;positivity)
  change staticK y z - clipK z ≤ _ at h
  have m := mul_le_mul_of_nonneg_right h (gp_nonneg
    (by unfold shellRate;positivity : 0 < shellRate d y) z)
  have b := mul_le_mul_of_nonneg_left (gauss_tilt hd hy ‖z.1-z.2‖)
    (show 0 ≤ slopeK y by unfold slopeK;positivity)
  unfold staticMode rawMode lossK
  unfold sep gPair at m
  unfold gPair
  linarith only [m,b]

theorem freeze_cost (hd : 0 < d) {y : ℝ} (hy : 0 < y)
    {g : E d → ℝ} (cg : Continuous g) (p : ∀ x, 0 ≤ g x) :
    pairCost g (staticMode y) ≤ pairCost g (rawMode y) + lossK y * tiltStep d * ∫ x, g x^2 ∂freqVol d := by
  let a := (1+tiltStep d)*shellRate d y
  let L := lossK y * tiltStep d
  have l : 0 ≤ L := by unfold L lossK slopeK tiltStep;positivity
  have h := gp_schur (show 0 < a by unfold a tiltStep shellRate;positivity) cg
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left h l) (pairCost g (rawMode y)))
  have i (k : EP d → ℝ) (u : Continuous k) :
      Integrable (fun z => k z * (g z.1 * g z.2)) ((freqVol d).prod (freqVol d)) :=
    pair_int (by fun_prop)
  unfold pairCost
  rw [← integral_const_mul,← integral_add (i _ (raw_cont _ _)) ((i _ (gp_cont _ _)).const_mul L)]
  apply integral_mono (i _ (static_cont _ _)) ((i _ (raw_cont _ _)).add ((i _ (gp_cont _ _)).const_mul L))
  intro z
  dsimp only
  have w := mul_le_mul_of_nonneg_right (freeze_point hd hy z) (mul_nonneg (p z.1) (p z.2))
  simpa only [L,a,add_mul,mul_assoc,Pi.add_apply] using w

end PlaneWave
