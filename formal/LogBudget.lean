import HighLogs
import BallRatio

noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 3200000

def bandReserve (z : ℝ) := 1 - (831/1000*z+212/100*z^2)

theorem reserve_positive {z : ℝ} (hz : 0 < z) (hi : z ≤ 1/40) : 0 < bandReserve z := by
  unfold bandReserve
  nlinarith

theorem log_budget {s z : ℝ} (hz : 0 < z) (hi : z ≤ 1/40)
    (hs : 23304/100000 ≤ s) (ht : s ≤ 1/4) :
    log (1+2*s*z)/(2*z) - s + log (1-z) + log (1+z/4+z^2/16) +
      Bands.F z 3 - 2*log (1+308/1000*z) ≤ 831/1000*z+212/100*z^2 := by
  have p : 0 < s := by linarith
  have a : log (1+2*s*z)/(2*z) ≤ s-53/1000*z+z^2/48 := by
    rw [div_le_iff₀ (by positivity)]
    have l : 53/1000 ≤ s^2 := by nlinarith
    have r := pow_le_pow_left₀ p.le ht 3
    linarith only [log_pos_cubic (show 0 ≤ 2*s*z by positivity),
      mul_le_mul_of_nonneg_right l (sq_nonneg z),mul_le_mul_of_nonneg_right r
      (show 0 ≤ z^3 by positivity)]
  have b := log_neg_quartic hz.le (by linarith)
  have c := log_le_sub_one_of_pos (show 0 < 1+z/4+z^2/16 by positivity)
  have e := (Cells.log_bounds (x:=1) (b:=1) (v:=308/1000*z) zero_lt_one le_rfl (by linarith)).1
  rw [Cells.err,log_one] at e
  linarith only [a,b,c,density_peak hz hi,e,sq_nonneg z,show 0 ≤ z^3 by positivity,
    show 0 ≤ z^4 by positivity]

theorem band_factor {d : ℕ} [NeZero d] {s z : ℝ} (ez : z = 1/(d:ℝ)) (es : s = offset d)
    (hi : z ≤ 1/40) (hs : 23304/100000 ≤ s) (ht : s ≤ 1/4) :
    (1-z)*wallisFactor d*exp (Bands.F z 3) * bandReserve z ≤
      exp s * (radius d)^d * (1+308/1000*z)^2 := by
  have dp := dim_pos d
  have hz : 0 < z := by rw [ez]; positivity
  have sp : 0 < s := by linarith
  have r := (radius_range d).1
  have m := reserve_positive hz hi
  have a : 0 < 1-z := by linarith
  have b : 0 < wallisFactor d := by unfold wallisFactor; positivity
  have l : log ((radius d)^d) = -(log (1+2*s*z)/(2*z)) := by
    rw [log_pow, radius, log_inv,log_sqrt (by rw [← es]; positivity),
      ez,es]
    field_simp
    ring
  have e : wallisFactor d = 1+z/4+z^2/16 := by
    unfold wallisFactor
    rw [ez]
    field_simp
    ring
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) m.ne',log_mul (by positivity) (exp_pos _).ne',
    log_mul a.ne' b.ne',log_exp,log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,l,log_pow,e]
  have k := log_le_sub_one_of_pos m
  unfold bandReserve at k ⊢
  push_cast
  linarith only [k,log_budget hz hi hs ht]
end PlaneWave
