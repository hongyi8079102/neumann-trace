import ActionFull
import ConvolutionCheck

noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Upper Set
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem model_identity : actionIdentity := by
  intro s _
  rw [action_full]
  split
  next h =>
    rw [floorS,max_eq_left h]
    have z : Holds s cap (3/20) := by simpa only [cap,Nat.cast_ofNat] using hf s 3 20 (by decide)
    exact same_eq (short_sound z) (low_sound s) low_check
  next h =>
    rw [floorS,max_eq_right (le_of_not_ge h)]
    exact same_eq (short_sound (hx s)) (high_sound s) high_check

end GlobalDual
