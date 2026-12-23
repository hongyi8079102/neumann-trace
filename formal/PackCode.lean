namespace PlaneWave.Packed

def base : Nat := Nat.shiftLeft 1 6144
structure P where
  p : Nat
  n : Nat
  m : Nat
  d : Nat

def c (a : Nat) : P := ⟨a,0,a,1⟩
def x : P := ⟨base,0,1,1⟩
def frac (a b : Nat) : P := ⟨a,0,a,b⟩
def neg (a : P) : P := ⟨a.n,a.p,a.m,a.d⟩
def plus (a b : P) : P :=
  let g := Nat.gcd a.d b.d
  let k := b.d / g
  let l := a.d / g
  ⟨a.p*k+b.p*l,a.n*k+b.n*l,a.m*k+b.m*l,a.d*k⟩
def times (a b : P) : P :=
  ⟨a.p*b.p+a.n*b.n,a.n*b.p+a.p*b.n,a.m*b.m,a.d*b.d⟩
infixl:65 " +: " => plus
infixl:65 " -: " => fun a b => plus a (neg b)
infixl:70 " *: " => times
def power (a : P) : Nat → P
  | 0 => c 1
  | k+1 => power a k *: a

def fac : Nat → Nat
  | 0 => 1
  | k+1 => fac k * (k+1)
def cut (a : P) : Nat → P
  | 0 => c 0
  | n+1 => cut a n +: power a n *: frac 1 (fac n)

def y := x *: x
def blendW := c 1 +: power (frac 2 5 *: x) 12
def env : P :=
  let a := frac 39285 100000 *: y
  let b := frac 714 10000 *: y
  let r := frac 28285 100000 *: y
  frac 787 1000 *: (c 2 *: cut a 27 -: cut b 27) +:
  frac 213 1000 *: (cut r 27 +: frac (16*4857) 90000 *: y *: cut r 26 -:
  frac (8*4857^2) 900000000 *: (y *: y) *: cut r 25)
def major := blendW *: (frac 5000 3617 *: env)
def rate (j : Fin 4) : Nat := match j.val with
  | 0 => 0 | 1 => 93 | 2 => 1325 | _ => 1418
def gain (j : Fin 4) := match j.val with
  | 0 => frac 7 250 | 1 => c 1 | 2 => neg (frac 7 250) | _ => neg (c 1)
def arg (j : Fin 4) := frac (100+2*rate j) 100 *: x
def tails (z : P) : Nat → (P × P) × (P × P)
  | 0 => ((c 0,c 1),(c 1,z +: c 2))
  | n+1 =>
    let a := (tails z n).1
    let b := (tails z n).2
    (b, ((z +: c 2) *: b.1 +: c (n+1) *: a.1 +: c (2^(n+1)),
         (z +: c 2) *: b.2 +: c (n+1) *: a.2))
def den (j : Fin 4) := (tails (arg j) 24).1.2
def mom (j : Fin 4) (v : Bool) : Nat → P
  | 0 => if v then c 1 else (tails (arg j) 24).1.1
  | 1 => (if v then c 0 else den j) -: arg j *: mom j v 0
  | n+2 => c (n+1) *: mom j v n -: arg j *: mom j v (n+1)
def sum4 (f : Fin 4 → P) := f 0 +: f 1 +: f 2 +: f 3
def prod4 (f : Fin 4 → P) := f 0 *: f 1 *: f 2 *: f 3
def other (j : Fin 4) := prod4 fun i => if i.val == j.val then c 1 else den i
def total := prod4 den
def wt (j : Fin 4) (l : Nat) :=
  sum4 fun i => gain j *: gain i *: frac (fac l * 100^(l+1)) ((100+rate j+rate i)^(l+1))
def tab (j : Fin 4) (v : Bool) : Nat → Nat → Nat → P
  | 0,k,l => mom j v k *: wt j l
  | n+1,k,l =>
    (y -: c 3) *: tab j v n k l +: (c 2 *: x) *: tab j v n (k+1) l +:
    tab j v n (k+1+1) l +: c 2 *: tab j v n k (l+1)
def raise (s : P) (f : Nat → Nat → P) (k l : Nat) :=
  (s +: y) *: f k l +: x *: f (k+1) l +: f k (l+1)
def gauss (s : P) (j : Fin 4) (v : Bool) (n : Nat) :=
  raise s (raise s (tab j v n)) 0 0
structure Params where
  s : P
  b : P
  z1 : P
  z2 : P
  z3 : P
  z4 : P
def val (a : Params) (f : Nat → P) :=
  blendW *: f 0 -: a.z1 *: (frac 1 4 *: f 2) +:
  a.z2 *: (frac 1 32 *: f 4 -: frac 3 4 *: f 2 -: frac 1 6 *: f 3) +:
  a.z3 *: (frac 3 16 *: f 4 +: frac 1 24 *: f 5) +:
  a.z4 *: (frac 9 32 *: f 4 +: frac 1 8 *: f 5 +: frac 1 72 *: f 6)
def comp (a : Params) (j : Fin 4) (v : Bool) :=
  neg (a.b *: other j *: val a (gauss a.s j v))
def const (a : Params) :=
  total *: major *: (c 1 -: frac 831 1000 *: a.z1 -: frac 212 100 *: a.z2) +:
    sum4 (fun j => comp a j false)
end PlaneWave.Packed
