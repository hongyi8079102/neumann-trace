import Radix
import SignTest
noncomputable section
namespace PlaneWave.Projective
open Packed
set_option maxHeartbeats 2000000
variable {B : ℕ} {u a : ℝ} {v : P}

theorem weight_ok (hu : 0 ≤ u) (B k z : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ D B u z (weight B k z) a := by
  induction k generalizing z with
  | zero => exact ⟨z,by positivity,.num _ _⟩
  | succ k ih =>
    obtain ⟨s,p,l⟩ := ih (z % B^(2^k))
    obtain ⟨t,q,r⟩ := ih (z / B^(2^k))
    have x : D B u B 1 u := by simpa using D.cons 0 (D.num (B:=B) u 1)
    refine ⟨s+u^(2^k)*t,by positivity,?_⟩
    simpa only [one_pow,one_mul,Nat.mod_add_div,weight] using l.add ((x.pow (2^k)).mul r)

theorem positive_ok (hu : 0 ≤ u) (h : Holds B u v a) (k : ℕ) (e : positive B k v = true) : 0 < a := by
  simp only [positive,decide_eq_true_eq] at e
  obtain ⟨d,i,j,x,y,p,q,t,f⟩ := h
  let z := v.p-v.n
  obtain ⟨s,l,g⟩ := weight_ok hu B k (z/B)
  have g' : D B u z (z%B+weight B k (z/B)) (((z%B:ℕ):ℝ)+u*s) := by
    simpa only [Nat.mod_add_div] using D.cons (z%B) g
  have m := e.2.2
  have eq := p.eq (g'.add q) (by omega) (by unfold z;omega) (Nat.sub_add_cancel e.1).symm
  have b : (0:ℝ) < ((z%B:ℕ):ℝ) := by exact_mod_cast e.2.1
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg v.d)
  rw [f,eq,add_sub_cancel_right]
  positivity

theorem eval_pos {g : F} (hu : 0 ≤ u) (h : Eval B u g a) (k : ℕ)
    (e : positive B k g.v = true) : 0 < a :=
  pos_of_mul_pos_right (positive_ok hu h k e) (by positivity)

end PlaneWave.Projective
