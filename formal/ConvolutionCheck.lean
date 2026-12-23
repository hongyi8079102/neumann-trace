import PolynomialAction
import ScoreSound
import KernelBatch0
import KernelBatch1
import KernelBatch2

noncomputable section
namespace GlobalDual
open PlaneWave.Packed Coercive
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

theorem compress {s t : ℝ} {v : P} {d : ℕ} {l : List (ℕ × ℕ)}
    (h : Holds s v t) (p : 0 < d) (eq : same v (encode l *: frac 1 d) = true) :
    Holds s (encode l *: frac 1 d) t := by
  have a := (encode_sound l s).mul (hf s 1 d p)
  rw [same_eq h a eq]
  exact a

def combine (j w : ℕ) (h a b c' : P) :=
  let z := h +: frac (31*j*j) 10
  frac w (10^14) *: (power z 2 *: a +: c 2 *: z *: b +: c')

theorem combine_sound {s h : ℝ} {v a b d : P} (z : Holds s v h) {j : ℕ} (w : ℕ)
    (p : Holds s a (integralSeries s j 0 80)) (q : Holds s b (integralSeries s j 1 80))
    (r : Holds s d (integralSeries s j 2 80)) :
    Holds s (combine j w v a b d) (component s h j w) := by
  have u : Holds s (v +: frac (31*j*j) 10) (h+2*Y j) := by
    have k := z.add (hf s (31*j*j) 10 (by decide))
    rw [show 2*Y j = (↑(31*j*j:ℕ):ℝ)/↑(10:ℕ) by unfold Y;push_cast;ring]
    exact k
  have t : Holds s (frac w (10^14)) ((w:ℝ)/10^14) := by
    rw [show (10:ℝ)^14 = ((10^14:ℕ):ℝ) by norm_num]
    exact hf s w _ (by decide)
  have two : Holds s (c 2) 2 := by simpa using hc s 2
  rw [eval_component]
  exact t.mul ((((u.pow 2).mul p).add ((two.mul u).mul q)).add r)

def shortCode (h : P) :=
  combine 1 775977920246 h compressed10 compressed11 compressed12 +:
  combine 2 149579766 h compressed20 compressed21 compressed22 +:
  combine 3 56500525 h compressed30 compressed31 compressed32

theorem short_sound {s h : ℝ} {v : P} (a : Holds s v h) :
    Holds s (shortCode v) (full s h) := by
  have t10 : Holds s compressed10 (integralSeries s 1 0 80) :=
    compress (l:=terms10) (d:=denominator10) (v:=series 1 0 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match10
  have t11 : Holds s compressed11 (integralSeries s 1 1 80) :=
    compress (l:=terms11) (d:=denominator11) (v:=series 1 1 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match11
  have t12 : Holds s compressed12 (integralSeries s 1 2 80) :=
    compress (l:=terms12) (d:=denominator12) (v:=series 1 2 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match12
  have t20 : Holds s compressed20 (integralSeries s 2 0 80) :=
    compress (l:=terms20) (d:=denominator20) (v:=series 2 0 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match20
  have t21 : Holds s compressed21 (integralSeries s 2 1 80) :=
    compress (l:=terms21) (d:=denominator21) (v:=series 2 1 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match21
  have t22 : Holds s compressed22 (integralSeries s 2 2 80) :=
    compress (l:=terms22) (d:=denominator22) (v:=series 2 2 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match22
  have t30 : Holds s compressed30 (integralSeries s 3 0 80) :=
    compress (l:=terms30) (d:=denominator30) (v:=series 3 0 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match30
  have t31 : Holds s compressed31 (integralSeries s 3 1 80) :=
    compress (l:=terms31) (d:=denominator31) (v:=series 3 1 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match31
  have t32 : Holds s compressed32 (integralSeries s 3 2 80) :=
    compress (l:=terms32) (d:=denominator32) (v:=series 3 2 80)
      (series_sound s (by decide) (by decide) (by decide)) (by decide) match32
  exact ((combine_sound a 775977920246 t10 t11 t12).add
    (combine_sound a 149579766 t20 t21 t22)).add (combine_sound a 56500525 t30 t31 t32)

theorem low_check : same (shortCode cap) lowCode = true := by decide +kernel
theorem high_check : same (shortCode x) highCode = true := by decide +kernel

end GlobalDual
