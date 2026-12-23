import ScoreCode
namespace GlobalDual
open PlaneWave.Packed

def rawPos (k : Nat) :=
  prim 220 320 59 k trialCode.p + prim 220 4 59 k trialCode.n
def rawNeg (k : Nat) :=
  prim 220 4 59 k trialCode.p + prim 220 320 59 k trialCode.n
def raw (k : Nat) : P := ⟨rawPos k, rawNeg k, rawPos k + rawNeg k, common 220 * trialCode.d⟩
def chooseN (n i : Nat) := fac n / (fac i * fac (n-i))
def alt (i : Nat) (v : P) := if i%2 == 0 then v else neg v

def row (n b : Nat) : Nat → P
  | 0 => c 0
  | m+1 => x *: row n b m +: alt m (c (chooseN n m) *: raw (m+b))

def series (j b : Nat) : Nat → P
  | 0 => c 0
  | k+1 => series j b k +: alt k
      (frac (5^k) ((62*j*j)^k * fac k) *: row (2*k) b (2*k+1))

def extract (j w : Nat) (h : P) :=
  let z := h +: frac (31*j*j) 10
  frac w (10^14) *: (power z 2 *: series j 0 80 +:
    c 2 *: z *: series j 1 80 +: series j 2 80)

def composite (h : P) :=
  extract 1 775977920246 h +: extract 2 149579766 h +: extract 3 56500525 h

end GlobalDual
