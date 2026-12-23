import ModeTransfer
import RawEnergy
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Coercive Filter Topology
set_option maxHeartbeats 1900000
variable {d : ℕ}

def modeError (j : ℝ) := Coercive.weight j * lossK (Y j)
def freezeConstant := modeError 1 + modeError 2 + modeError 3

theorem mode_bound (hd : 32 < d) {g : E d → ℝ} (cg : Continuous g) (p : ∀ x, 0 ≤ g x)
    {j : ℝ} (hj : 0 < j) :
    shellMode j (depthField g) ≤ weightedCost g j + modeError j * tiltStep d *
      (ballVol d * ∫ x, g x^2 ∂freqVol d) := by
  have a := freeze_cost (show 0 < d by omega) (show 0 < Y j by unfold Y;positivity) cg p
  have h := mul_le_mul_of_nonneg_left a (show 0 ≤ Coercive.weight j * ballVol d from
    mul_nonneg (by unfold Coercive.weight;positivity) measureReal_nonneg)
  refine (transfer_mode hd cg p hj).trans (h.trans_eq ?_)
  unfold weightedCost modeError
  ring

theorem split_diagonal {f : ShellField d} (i : MemLp (shellSize f) 2 halfLine) :
    frozenEnergy f = 12/25 * (∫ s, shellSize f s ^ 2 ∂halfLine) +
      (shellMode 1 f + shellMode 2 f + shellMode 3 f) := by
  have a : μ₁ ≤ halfLine := Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have b : volume.restrict (Ioi (16:ℝ)) ≤ halfLine :=
    Measure.restrict_mono (Ioi_subset_Ici (by norm_num)) le_rfl
  have w : Disjoint Upper.window (Ioi (16:ℝ)) :=
    disjoint_left.mpr fun _ g k => (not_lt.mpr g.2) k
  unfold frozenEnergy shellEnergy massSq halfLine
  rw [← Icc_union_Ioi_eq_Ici (by norm_num : (0:ℝ) ≤ 16),
    setIntegral_union w measurableSet_Ioi (i.mono_measure a).integrable_sq (i.mono_measure b).integrable_sq]
  ring

/-- Equation (28) with an explicit dimension-independent constant. -/
theorem freeze_energy (hd : 32 < d) {g : E d → ℝ} (cg : Continuous g) (p : ∀ x, 0 ≤ g x) :
    frozenEnergy (depthField g) ≤ densityEnergy g + freezeConstant * tiltStep d *
      (ballVol d * ∫ x, g x^2 ∂freqVol d) := by
  haveI : NeZero d := ⟨by omega⟩
  rw [split_diagonal (field_mem hd cg),field_norm hd cg,densityEnergy,density_split cg,freezeConstant]
  linarith only [mode_bound hd cg p (j:=1) (by norm_num),mode_bound hd cg p (j:=2) (by norm_num),
    mode_bound hd cg p (j:=3) (by norm_num)]

theorem freeze_limit :
    Tendsto (fun d => freezeConstant * tiltStep d * 9) atTop (𝓝 0) := by
  have t : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop t
  have s : Tendsto tiltStep atTop (𝓝 0) := by
    simpa only [tiltStep,sqrt_div zero_le_one,sqrt_one,sqrt_zero] using u.sqrt
  simpa using (s.const_mul freezeConstant).mul_const 9

end PlaneWave
