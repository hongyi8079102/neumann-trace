import ActionCode
import TrialNorm
namespace GlobalDual
open PlaneWave.Packed
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

def cap := frac 3 20
def polySrc := cut (neg (x *: frac 1 2)) 46
def mainGap := x *: polySrc -: frac 12 25 *: power x 2 *: trialCode -: highCode
def adjust (h : P) := frac 25 1000 +: frac 103 1000 *: x -: frac 83 100 *: (h -: cap)
def lowGap := cap *: polySrc -: lowCode +: adjust cap
def midGap := x *: polySrc -: highCode +: adjust x
def linearCode := (x *: polySrc +: mainGap) *: trialCode

def lossCode (v : P) := v *: v
def lossTest (f g h : P) (n : ℕ) :=
  let valid (v : P) := decide (v.m < base) && decide (v.p < base^n) && decide (v.n < base^n)
  let pos := positive f n 0 3 * g.d * h.d + positive g n 3 4 * f.d * h.d + positive h n 4 320 * f.d * g.d
  let negSum := negative f n 0 3 * g.d * h.d + negative g n 3 4 * f.d * h.d + negative h n 4 320 * f.d * g.d
  valid f && valid g && valid h && decide (10^7*pos ≤ 10^7*negSum + common n*f.d*g.d*h.d)

theorem score_check : checkIntegral linearCode 219 4 320 73244 100000 = true := by decide +kernel

theorem loss_check : lossTest (lossCode lowGap) (lossCode midGap) (lossCode mainGap) 321 = true := by
  decide +kernel

end GlobalDual
