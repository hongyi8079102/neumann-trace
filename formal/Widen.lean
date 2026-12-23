import ProjectiveSound
import SquareTest
noncomputable section
namespace PlaneWave.Projective
open Packed
set_option maxHeartbeats 2000000

theorem move_ok (S B k z : ℕ) (u : ℝ) :
    ∃ a : ℝ, D S u z (weight S k z) a ∧ D B u (move S B k z) (weight S k z) a := by
  induction k generalizing z with
  | zero => exact ⟨z,.num _ _,.num _ _⟩
  | succ k ih =>
    obtain ⟨s,l,L⟩ := ih (z%S^(2^k))
    obtain ⟨t,r,R⟩ := ih (z/S^(2^k))
    have x (n : ℕ) : D n u n 1 u := by simpa using D.cons 0 (D.num (B:=n) u 1)
    refine ⟨s+u^(2^k)*t,?_,?_⟩
    · simpa only [one_pow,one_mul,Nat.mod_add_div,weight] using l.add (((x S).pow (2^k)).mul r)
    · simpa only [one_pow,one_mul,move,weight] using L.add (((x B).pow (2^k)).mul R)

theorem expand_ok {S B : ℕ} {u h : ℝ} {f g : F} (k : ℕ)
    (e : Eval S u f h) (b : Eval B u g h) : Eval B u (expand S B k f g) h := by
  unfold expand
  dsimp only
  split
  · rename_i lt
    obtain ⟨d,i,j,v,w,p,q,t,m⟩ := e
    obtain ⟨s,l,L⟩ := move_ok S B k f.v.p u
    obtain ⟨r,n,N⟩ := move_ok S B k f.v.n u
    have a := p.eq l (by omega) (by omega) rfl
    have c := q.eq n (by omega) (by omega) rfl
    rw [a,c] at m
    exact ⟨d,_,_,_,_,L,N,lt.2,m⟩
  · exact b

theorem wide_ok {S B d : ℕ} {i : Input} (hd : 2 ≤ d) (hi : d ≤ 41) (hb : 0 < i.bot)
    (hs : capFactor (d-2) (capLength d) < 1) {u : ℝ} (hu : 0 ≤ u) :
    Eval B u (wide S B d i.root i.ceiling)
      (polyGap d (rootValue i) (ceilingValue i) (u/(1+u))) := by
  haveI : NeZero d := ⟨by omega⟩
  have m := inverse (mass_ok hd hi B B) (lower_positive hd hi) u
  have w := inverse (wall_ok B B (d-2)) (wallis_floor _).1 u
  have a := coord_ok S hu
  have e := coord_ok B hu
  have l := fun v => expand_ok 9 (line_ok hd hi a v) (line_ok hd hi e v)
  have c := expand_ok 9 (cap_ok a d) (cap_ok e d)
  have p := expand_ok 8 (floor_ok hd hi (y_ok a d)) (floor_ok hd hi (y_ok e d))
  have z := (((l true).mul c).add (l false)).add (((hc u (2^i.mag)).mul (loss_ok B u hs)).fix)
  have t := ((hf u i.top i.bot hb).mul (m.pow 2)).fix
  convert p.sub (t.mul (((sine_ok e (d-1)).mul w.fix).mul z)) using 1
  simp only [polyGap,polyNumerator,rootValue,ceilingValue,div_eq_mul_inv,inv_pow]

end PlaneWave.Projective
