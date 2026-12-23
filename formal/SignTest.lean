import Projective
namespace PlaneWave.Projective
open Packed

/-- Sum of the first 2^k digits. The high part is checked separately. -/
def weight (B : Nat) : Nat → Nat → Nat
  | 0,z => z
  | k+1,z =>
    let r := B^(2^k)
    weight B k (z%r) + weight B k (z/r)

def positive (B k : Nat) (v : P) :=
  let z := v.p-v.n
  decide (v.n ≤ v.p ∧ 0 < z%B ∧ weight B k (z/B) + z%B + v.m < B)

structure Input where
  bits : Nat
  depth : Nat
  top : Nat
  bot : Nat
  mag : Nat
def Input.radix (i : Input) := Nat.shiftLeft 1 i.bits
def Input.root (i : Input) := frac i.top i.bot
def Input.ceiling (i : Input) := c (2^i.mag)

def checkAt (i : Input) (d : Nat) (h : F) :=
  let B := i.radix
  positive B i.depth (bound B d i.ceiling h).v &&
  positive B i.depth (gap B d i.root i.ceiling h).v
def check (d : Nat) (i : Input) :=
  decide (0 < i.bot) && below (radiusSq d) (power i.root 2) && small (tailF d) &&
  checkAt i d (fixed (c 1)) && checkAt i d (coord i.radix)
end PlaneWave.Projective
