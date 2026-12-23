import DigitIntegral
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Set
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def fitsCode (v : P) (n : ℕ) := v.m < base ∧ v.p < base^n ∧ v.n < base^n

theorem decode {v : P} {n : ℕ} {s r : ℝ} (h : Holds s v r) (l : fitsCode v n) :
    r*v.d = readPoly n v.p s - readPoly n v.n s := by
  obtain ⟨_,i,j,a,b,t,u,e,k⟩ := h
  rw [k,read_sound t ((Nat.le_add_right i j).trans_lt (e.trans_lt l.1)) l.2.1,
    read_sound u ((Nat.le_add_left j i).trans_lt (e.trans_lt l.1)) l.2.2]

def positive (v : P) (n a b : ℕ) := prim n b n 0 v.p + prim n a n 0 v.n
def negative (v : P) (n a b : ℕ) := prim n b n 0 v.n + prim n a n 0 v.p

theorem integral_eq {v : P} {n a b : ℕ} {f : ℝ → ℝ}
    (h : ∀ s, Holds s v (f s)) (l : fitsCode v n) (e : a ≤ b) :
    (common n:ℝ)*v.d * (∫ s in Ioc (a/20:ℝ) (b/20:ℝ), f s) =
      (positive v n a b:ℝ) - negative v n a b := by
  have r (s : ℝ) : (v.d:ℝ)*f s = readPoly n v.p s - readPoly n v.n s :=
    (mul_comm _ _).trans (decode (h s) l)
  have i (p : ℕ) : IntegrableOn (readPoly n p) (Ioc (a/20:ℝ) (b/20:ℝ)) :=
    ((read_cont _ _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have u (p : ℕ) := prim_eq (N:=n) (k:=0) (n:=n) (by omega) p a b e
  simp only [pow_zero,one_mul] at u
  rw [mul_assoc,← integral_const_mul]
  simp_rw [r]
  rw [integral_sub (i v.p) (i v.n),mul_sub,u,u]
  simp only [positive,negative,Nat.cast_add]
  ring

def checkIntegral (v : P) (n a b c d : ℕ) : Bool :=
  decide (v.m < base) && decide (v.p < base^n) && decide (v.n < base^n) &&
  decide (d * positive v n a b ≤ d * negative v n a b + c * common n * v.d)

theorem integral_le {v : P} {n a b c d : ℕ} {f : ℝ → ℝ}
    (h : ∀ s, Holds s v (f s)) (e : a ≤ b) (q : 0 < d)
    (check : checkIntegral v n a b c d = true) :
    (∫ s in Ioc (a/20:ℝ) (b/20:ℝ), f s) ≤ (c:ℝ)/d := by
  simp only [checkIntegral,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨g,j⟩,k⟩,t⟩ := check
  have z := integral_eq h (n:=n) ⟨g,j,k⟩ e
  have l : 0 < common n := by rw [common,fac_eq];positivity
  have m := (h 0).1
  have r : (d:ℝ) * positive v n a b ≤ (d:ℝ) * negative v n a b + (c:ℝ)*common n*v.d :=
    by exact_mod_cast t
  rw [le_div_iff₀ (by positivity)]
  have p : 0 < (common n:ℝ)*(v.d:ℝ) := mul_pos (Nat.cast_pos.mpr l) (Nat.cast_pos.mpr m)
  refine le_of_mul_le_mul_left ?_ p
  rw [← mul_assoc,z]
  linarith only [r]

end GlobalDual
