import SignTest
namespace PlaneWave.Projective
open Packed

/-- Change the digit width only at the final products. -/
def move (S B : Nat) : Nat → Nat → Nat
  | 0,z => z
  | k+1,z =>
    let r := S^(2^k)
    move S B k (z%r) + B^(2^k) * move S B k (z/r)

def expand (S B k : Nat) (f : F) (fallback : F) : F :=
  let v := f.v
  if v.m < S ∧ weight S k v.p + weight S k v.n ≤ v.m then
    ⟨⟨move S B k v.p,move S B k v.n,v.m,v.d⟩,f.k⟩
  else fallback

def wide (S B d : Nat) (r C : P) :=
  let L := fun a => expand S B 9 (line S d (coord S) a) (line B d (coord B) a)
  let T := expand S B 9 (capF S d (coord S)) (capF B d (coord B))
  let U := expand S B 8 (floorF S d (yF d (coord S))) (floorF B d (yF d (coord B)))
  let N := addF B (addF B (mulF (L true) T) (L false)) (fixed (C *: loss d))
  subF B U (mulF (fixed (r *: power (invP (mass d)) 2))
    (mulF (mulF (sine B (d-1) (coord B)) (fixed (invP (wall (d-2))))) N))

structure Pivot where
  j : Nat
  r : Nat
  q : Nat

structure Witness where
  a : Nat
  b : Nat
  z : Nat
  scale : Nat

/-- Recover the two exceptional coefficients by a remainder modulo (q B - r)^2.
    Only the identity and sign tests below contribute to soundness. -/
def guess (B : Nat) (p : Pivot) (f : F) : Witness :=
  let x := f.v.p - f.v.n
  let t := p.q*B-p.r
  let m := t^2
  let l := x*p.q^f.k
  let u := (l*p.r%m + m - l*(p.j*t)%m)%m
  let D := p.r^(p.j+1)*p.q^(f.k-p.j)
  ⟨u%B,u/B,(x*D-u*B^p.j)/m,D⟩

def valid (B k : Nat) (p : Pivot) (v : P) (w : Witness) :=
  let m := weight B k (w.z/B) + w.z%B
  decide (0 < p.r ∧ 0 < w.scale ∧ 0 < w.a ∧ 0 < w.z%B ∧
    v.m*w.scale+(p.q+p.r)^2*m+(w.a+w.b) < B ∧
    v.p*w.scale + 2*p.q*p.r*B*w.z =
      v.n*w.scale + ((p.q*B)^2+p.r^2)*w.z + (w.a+B*w.b)*B^p.j)

def squareCheck (d bits : Nat) (i : Input) (p : Pivot) :=
  let S := Nat.shiftLeft 1 bits
  let B := i.radix
  let f := wide S B d i.root i.ceiling
  decide (0 < i.bot) && below (radiusSq d) (power i.root 2) && small (tailF d) &&
  checkAt i d (fixed (c 1)) && positive S 9 (bound S d i.ceiling (coord S)).v &&
  valid B i.depth p f.v (guess B p f)
end PlaneWave.Projective
