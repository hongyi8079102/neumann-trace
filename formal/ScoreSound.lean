import ScoreCode
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Set Upper
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def lowFun (s : ℝ) := evaluate lowList s * (1/(lowDen:ℝ))
def highFun (s : ℝ) := evaluate highList s * (1/(highDen:ℝ))
def mainFun (s : ℝ) := s*src s - 12/25*s^2*candidate s - highFun s
def lineFun (s : ℝ) := (s*src s + mainFun s)*candidate s
def correction (s h : ℝ) := 25/1000+103/1000*s-83/100*(h-3/20)
def lowFunGap (s : ℝ) := 3/20*src s - lowFun s + correction s (3/20)
def midFunGap (s : ℝ) := s*src s - highFun s + correction s s

theorem low_sound (s : ℝ) : Holds s lowCode (lowFun s) := by
  simpa only [lowCode,lowFun,Nat.cast_one] using (encode_sound lowList s).mul
    (hf s 1 lowDen (by decide))

theorem high_sound (s : ℝ) : Holds s highCode (highFun s) := by
  simpa only [highCode,highFun,Nat.cast_one] using (encode_sound highList s).mul
    (hf s 1 highDen (by decide))

theorem src_sound (s : ℝ) : Holds s polySrc (src s) := by
  have k := cut_h ((hx s).mul (hf s 1 2 (by decide))).negate 46
  simpa only [src,polySrc,PlaneWave.truncExp,PlaneWave.expCut,Nat.cast_one,Nat.cast_ofNat,
    mul_one_div,show 45+1=46 by rfl] using k

theorem main_sound (s : ℝ) : Holds s mainGap (mainFun s) := by
  have h : Holds s (frac 12 25) (12/25) := by exact_mod_cast hf s 12 25 (by decide)
  exact (((hx s).mul (src_sound s)).sub ((h.mul ((hx s).pow 2)).mul
    (candidate_sound s))).sub (high_sound s)

theorem adjust_sound {s a : ℝ} {v : P} (h : Holds s v a) :
    Holds s (adjust v) (correction s a) := by
  simpa only [adjust,correction,cap,Nat.cast_ofNat] using
    ((hf s 25 1000 (by decide)).add ((hf s 103 1000 (by decide)).mul (hx s))).sub
      ((hf s 83 100 (by decide)).mul (h.sub (hf s 3 20 (by decide))))

theorem low_gap_sound (s : ℝ) : Holds s lowGap (lowFunGap s) := by
  have c : Holds s cap (3/20) := by simpa only [cap,Nat.cast_ofNat] using hf s 3 20 (by decide)
  exact ((c.mul (src_sound s)).sub (low_sound s)).add (adjust_sound c)

theorem mid_gap_sound (s : ℝ) : Holds s midGap (midFunGap s) :=
  (((hx s).mul (src_sound s)).sub (high_sound s)).add (adjust_sound (hx s))

theorem line_integral : (∫ s in Ioc (1/5:ℝ) 16, lineFun s) ≤ 73244/100000 := by
  have h (s : ℝ) : Holds s linearCode (lineFun s) :=
    (((hx s).mul (src_sound s)).add (main_sound s)).mul (candidate_sound s)
  convert integral_le h (by decide) (by decide) score_check using 2; norm_num

end GlobalDual
