import PackCode
namespace PlaneWave.Packed

def digits : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | k+1,p,n => (p%base - n%base) :: digits k (p/base) (n/base)
def horner : List Nat → Nat
  | [] => 0
  | a::l => a + base * horner l
def poly (l : List Nat) (d : Nat) : P := ⟨horner l,0,l.sum,d⟩

structure Split where
  lo : List Nat
  hi : List Nat
  d : Nat
def split (v : P) : Split := ⟨digits 161 v.p v.n,digits 161 v.n v.p,v.d⟩
def Split.pos (s : Split) := poly s.lo s.d
def Split.negP (s : Split) := poly s.hi s.d

def unit := 100000
-- Weighted evaluation of the signed coefficients at r/unit.
def weighted (j r : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | n+1,i,p,q =>
    let a := (p%base)*(j-i)+(q%base)*(i-j)
    a*unit^n + r*weighted j r n (i+1) (p/base) (q/base)
structure Block where
  r : Nat
  a : Nat
  b : Nat
  d : Nat
  l : List Nat

def terms (j a b d : Nat) := power x j *: (frac a d +: x *: frac b d)
def make (j r : Nat) (v : P) : Block :=
  let a := (weighted (j+1) r 81 0 v.p v.n - weighted (j+1) r 81 0 v.n v.p) * r
  let b := (weighted j r 81 0 v.n v.p - weighted j r 81 0 v.p v.n) * unit
  let d := v.d * unit^(80-j)*r^(j+1)
  let rem := v -: terms j a b d
  let root := ((rem.p-rem.n)*unit^2)/((base*unit-r)^2)
  ⟨r,a,b,d,digits 81 root 0⟩

def Block.pack (w : Block) (j : Nat) :=
  terms j w.a w.b w.d +: power (x -: frac w.r unit) 2 *: poly w.l w.d
def Block.ok (w : Block) := decide (0 < w.d ∧ 0 < w.a ∧ 0 < w.r ∧ 0 < w.l.headD 0)
def same (v w : P) :=
  let t := v -: w
  (t.p == t.n) && decide (t.m < base)
def low (f : P) : P := ⟨f.p % (base^80), f.n % (base^80),f.m,f.d⟩
def high (f : P) : P := ⟨f.p / (base^80), f.n / (base^80),f.m,f.d⟩
def slopes (a : Params) (j : Fin 4) := split (comp a j true)
def residual (a : Params) :=
  const a -: c 8105503 *: sum4 (fun j => (slopes a j).negP)
def slopeOK (a : Params) (j : Fin 4) :=
  let s := slopes a j
  decide (0 < s.d) && same (comp a j true) (s.pos -: s.negP)
def check (a : Params) (r t : Nat) :=
  let f := residual a
  let w := make 62 r (low f)
  let z := make 26 t (high f)
  slopeOK a 0 && slopeOK a 1 && slopeOK a 2 && slopeOK a 3 &&
    w.ok && z.ok && same f (w.pack 62 +: power x 80 *: z.pack 26)
end PlaneWave.Packed
