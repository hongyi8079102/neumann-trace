import PackCode

namespace PlaneWave.Projective
open Packed
structure F where
  v : P
  k : Nat

def fixed (v : P) : F := ⟨v,0⟩
def coord (B : Nat) : F := ⟨⟨B,0,1,1⟩,1⟩
def liftBy (B n : Nat) : P := ⟨(1+B)^n,0,2^n,1⟩
def addF (B : Nat) (a b : F) : F :=
  let k := max a.k b.k
  ⟨a.v *: liftBy B (k-a.k) +: b.v *: liftBy B (k-b.k),k⟩
def subF (B : Nat) (a b : F) := addF B a ⟨neg b.v,b.k⟩
def mulF (a b : F) : F := ⟨a.v *: b.v,a.k+b.k⟩
def powF (a : F) (n : Nat) : F := ⟨power a.v n,a.k*n⟩
def totalF (B : Nat) (f : Nat → F) : Nat → F
  | 0 => fixed (c 0)
  | n+1 => addF B (totalF B f n) (f n)
def totalP (f : Nat → P) : Nat → P
  | 0 => c 0
  | n+1 => totalP f n +: f n

def invP (v : P) := frac v.d (v.p-v.n)
def off (d : Nat) := if d ≤ 32 then frac (276*d+190) (1000*d) else frac (27515*d+19600) (100000*d)
def dec (d : Nat) := if d ≤ 32 then frac (782*d+520) (1000*d) else frac (7814*d+5620) (10000*d)
def ta (d : Nat) := if d ≤ 32 then frac (45*d+72) (400*d) else frac 109 1000
def mi (d : Nat) := if d ≤ 32 then frac 99 500 else frac 11 50
def be (d : Nat) := if d ≤ 32 then frac 1 2 else frac 251 500
def de (d : Nat) := if d ≤ 32 then frac 223 2000 else frac 29 250
def coeff (a : P) (j : Nat) := power (neg a) j *: frac 1 (fac j)
def unitM (d : Nat) : Nat → P
  | 0 => c 1
  | j+1 => frac (d*(j+1)) (d+2*(j+1)) *: unitM d j
def mass (d : Nat) := totalP (fun j => coeff (dec d) j *:
    (off d *: unitM d j +: unitM d (j+1))) (2*(d+35)+2)
def wall : Nat → P
  | 0 => frac 31415926 20000000
  | 1 => c 1
  | n+2 => frac (n+1) (n+2) *: wall n
def factor (n : Nat) : Nat → P
  | 0 => c 1
  | j+1 => factor n j *: frac (n+1+j) (n+1+2*j)
def tip (n j : Nat) := factor n j *: frac 1 (n+1+2*j)
def length (d : Nat) := 5*d+60
def tailF (d : Nat) := factor (d-2) (length d)
def loss (d : Nat) := totalP (tip (d-2)) (length d) *: tailF d *: invP (c 1 -: tailF d)
def radiusSq (d : Nat) := power (c 1 +: frac 2 d *: off d) d
def below (v w : P) := decide (v.p*w.d + w.n*v.d ≤ w.p*v.d + v.n*w.d)
def small (v : P) := decide (v.p < v.d + v.n)

variable (B : Nat)
local infixl:65 " +. " => addF B
local infixl:65 " -. " => subF B
infixl:70 " *. " => mulF

def yF (d : Nat) (h : F) := fixed (c d) *. powF h 2
def edge (d : Nat) (h : F) (a : Bool) : Nat → F
  | 0 => fixed (if a then c 1 else c 0)
  | 1 => if a then fixed (c 0) -. yF d h else fixed (frac d (d-1)) *. h
  | j+2 =>
    let y := yF d h
    y *. (fixed (c (j+1)) *. (fixed (c d) -. y) *. edge d h a j -.
      fixed (c (d-1+2*(j+1))) *. edge d h a (j+1)) *. fixed (frac 1 (d-1+(j+1)))
def vol (d : Nat) (h : F) (a : Bool) : Nat → F
  | 0 => ((fixed (c d) -. yF d h) *. edge B d h a 0 -. edge B d h a 1) *. fixed (frac 1 d)
  | j+1 => ((fixed (c d) -. yF d h) *. (edge B d h a (j+1) +. fixed (c (j+1)) *. vol d h a j)
     -. edge B d h a (j+1+1)) *. fixed (frac 1 (d+2*(j+1)))
def line (d : Nat) (h : F) (a : Bool) :=
  let b := fixed (off d) +. yF d h
  totalF B (fun j => fixed (coeff (c 2 *: dec d) j) *.
    (powF b 2 *. vol B d h a j +. fixed (c 2) *. b *. vol B d h a (j+1) +.
      vol B d h a (j+1+1))) (2*d+55)
def capF (d : Nat) (h : F) := totalF B (fun j =>
  fixed (tip (d-2) j) *. powF (fixed (c 1) -. h) j) (length d)
def rt (h : F) : Nat → F
  | 0 => fixed (c 1)
  | n+1 => rt h n +. (fixed (c 1) -. powF h 2 -. powF (rt h n) 2) *. fixed (frac 1 2)
def sine (m : Nat) (h : F) := powF (fixed (c 1) -. powF h 2) (m/2) *.
  (if m%2 = 0 then fixed (c 1) else rt B h 6)
def trunc (n : Nat) (z : F) := totalF B (fun j =>
  powF (fixed (c 0) -. z) j *. fixed (frac 1 (fac j))) (n+1)
def floorF (d : Nat) (y : F) :=
  let t := fixed (ta d)
  let z := fixed (ta d +: de d) *. y
  let b := fixed (be d)
  fixed (frac 5000 3617) *. (fixed (c 1 -: mi d) *.
    (fixed (c 2) *. trunc B 75 (t *. y) -. trunc B 88 (fixed (c 4) *. t *. y)) +.
    fixed (mi d) *. ((fixed (c 1) +. fixed (frac 16 9) *. b *. y) *. trunc B 75 z -.
      fixed (frac 8 9) *. powF b 2 *. powF y 2 *. trunc B 76 z))
def gap (d : Nat) (r C : P) (h : F) :=
  let N := line B d h true *. capF B d h +. line B d h false +. fixed (C *: loss d)
  floorF B d (yF d h) -. fixed (r *: power (invP (mass d)) 2) *.
    (sine B (d-1) h *. fixed (invP (wall (d-2))) *. N)
def bound (d : Nat) (C : P) (h : F) := fixed C -. line B d h true
end PlaneWave.Projective
