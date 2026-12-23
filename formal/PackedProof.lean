import PackSound
import PackTest
noncomputable section
namespace PlaneWave.Packed
set_option maxHeartbeats 2500000
theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ k h => rw [fac,h,Nat.factorial_succ,mul_comm]

theorem cut_h {u a : ℝ} {v : P} (h : Holds u v a) (n : ℕ) : Holds u (cut v n) (expCut a n) := by
  induction n with
  | zero => simpa [cut,expCut] using hc u 0
  | succ k ih =>
    have q := ih.add ((h.pow k).mul (hf u 1 (fac k) (by rw [fac_eq];exact Nat.factorial_pos k)))
    rw [cut]
    simpa only [expCut,Finset.sum_range_succ,fac_eq,Nat.cast_one,mul_one_div] using q

theorem major_h (u : ℝ) :
    Holds u major ((1+blendPower u)*(5000/3617 * envCut (u^2) 25)) := by
  have hy : Holds u y (u^2) := by rw [sq]; exact (hx u).mul (hx u)
  have ha := (hf u 39285 100000 (by decide)).mul hy
  have hb := (hf u 714 10000 (by decide)).mul hy
  have hr := (hf u 28285 100000 (by decide)).mul hy
  have w := (hc u 1).add (((hf u 2 5 (by decide)).mul (hx u)).pow 12)
  have f := (hf u 787 1000 (by decide)).mul
    (((hc u 2).mul (cut_h ha 27)).sub (cut_h hb 27))
  have g := (hf u 213 1000 (by decide)).mul
    (((cut_h hr 27).add (((hf u (16*4857) 90000 (by decide)).mul hy).mul (cut_h hr 26))).sub
    (((hf u (8*4857^2) 900000000 (by decide)).mul (hy.mul hy)).mul (cut_h hr 25)))
  convert w.mul ((hf u 5000 3617 (by decide)).mul (f.add g)) using 1
  unfold envCut blendPower
  norm_num
  ring

theorem arg_h (u : ℝ) (j : Fin 4) : Holds u (arg j) ((1+2*rate4 j)*u) := by
  convert (hf u (100+2*rate j) 100 (by decide)).mul (hx u) using 1
  fin_cases j <;> norm_num [rate,rate4]

theorem tails_h {u z : ℝ} {v : P} (h : Holds u v z) (k : ℕ) :
    Holds u (tails v k).1.1 (tp z k) ∧ Holds u (tails v k).1.2 (tq z k) ∧
    Holds u (tails v k).2.1 (tp z (k+1)) ∧ Holds u (tails v k).2.2 (tq z (k+1)) := by
  induction k with
  | zero =>
    simpa [tails,tp,tq,tailPair] using
      And.intro (hc u 0) (And.intro (hc u 1) (And.intro (hc u 1) (h.add (hc u 2))))
  | succ k ih =>
    obtain ⟨a,b,d,e⟩ := ih
    rw [tails,tp_step,tq_step]
    have i := h.add (hc u 2)
    have j := hc u (k+1)
    refine ⟨d,e,?_,?_⟩
    · simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using
        (((i.mul d).add (j.mul a)).add (hc u (2^(k+1))))
    · simpa only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using (i.mul e).add (j.mul b)

def X (u : ℝ) (j : Fin 4) := (1+2*rate4 j)*u
def Q (u : ℝ) (j : Fin 4) := tq (X u j) 24

def seed (z : ℝ) (v : Bool) : ℕ → ℝ
  | 0 => if v then 1 else tp z 24
  | 1 => (if v then 0 else tq z 24) - z * seed z v 0
  | k+2 => (k+1:ℝ) * seed z v k - z * seed z v (k+1)

theorem den_h (u : ℝ) (j : Fin 4) : Holds u (den j) (Q u j) :=
  (tails_h (arg_h u j) 24).2.1

theorem mom_h (u : ℝ) (j : Fin 4) (v : Bool) (k : ℕ) :
    Holds u (mom j v k) (seed (X u j) v k) := by
  have z : Holds u (mom j v 0) (seed (X u j) v 0) := by
    cases v
    · rw [mom,seed,if_neg (by decide : ¬ false = true),if_neg (by decide : ¬ false = true)]; exact (tails_h (arg_h u j) 24).1
    · simpa [mom,seed] using hc u 1
  induction k using Nat.twoStepInduction with
  | zero => exact z
  | one =>
    rw [mom,seed]
    apply Holds.sub _ ((arg_h u j).mul z)
    cases v
    · exact den_h u j
    · simpa using hc u 0
  | more k a b =>
    rw [mom,seed]
    simpa only [Nat.cast_add,Nat.cast_one] using ((hc u (k+1)).mul a).sub ((arg_h u j).mul b)

theorem seed_eq {z : ℝ} (hz : 0 ≤ z) (e : ℝ) (k : ℕ) :
    tq z 24 * rationalMoment z e k = seed z false k + e * seed z true k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [rationalMoment,seed,ite_true,Bool.false_eq_true,ite_false,mul_one]
    rw [mul_div_cancel₀ _ (tq_pos hz _).ne']
  | one =>
    rw [rationalMoment,seed,show seed z true 1 = (if true = true then 0 else tq z 24) - z * seed z true 0 by rfl]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    have h : tq z 24 * rationalMoment z e 0 = seed z false 0 + e * seed z true 0 := by
      simp [rationalMoment,seed,mul_div_cancel₀ _ (tq_pos hz _).ne']
    linear_combination -z * h
  | more k a b =>
    rw [rationalMoment,seed,seed]
    linear_combination (k+1:ℝ)*a - z*b
end PlaneWave.Packed

namespace PlaneWave.Packed
set_option maxHeartbeats 3200000

theorem sum_h {u : ℝ} {f : Fin 4 → P} {g : Fin 4 → ℝ} (h : ∀ j, Holds u (f j) (g j)) :
    Holds u (sum4 f) (∑ j, g j) := by
  simpa [Fin.sum_univ_succ,add_assoc] using (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem prod_h {u : ℝ} {f : Fin 4 → P} {g : Fin 4 → ℝ} (h : ∀ j, Holds u (f j) (g j)) :
    Holds u (prod4 f) (∏ j, g j) := by
  simpa [Fin.prod_univ_succ,mul_assoc] using (((h 0).mul (h 1)).mul (h 2)).mul (h 3)

def rest (u : ℝ) (j : Fin 4) := ∏ i, if i = j then 1 else Q u i
theorem rest_h (u : ℝ) (j : Fin 4) : Holds u (other j) (rest u j) := by
  apply prod_h
  intro i
  by_cases e : i = j
  · simpa [e] using hc u 1
  · have ne := mt Fin.ext e
    simpa [ne,e] using den_h u i

theorem rest_eq (u : ℝ) (j : Fin 4) : commonDen u = rest u j * Q u j := by
  change (∏ i, Q u i) = _
  fin_cases j <;> simp [Fin.prod_univ_succ,rest] <;> ring

def W (j : Fin 4) (l : ℕ) :=
  ∑ i, gain4 j * gain4 i * (l.factorial / (1+rate4 j+rate4 i)^(l+1))

theorem wt_h (u : ℝ) (j : Fin 4) (l : ℕ) : Holds u (wt j l) (W j l) := by
  have h (i : Fin 4) : Holds u (gain i) (gain4 i) := by
    fin_cases i
    · simpa [gain,gain4] using hf u 7 250 (by decide)
    · simpa [gain,gain4] using hc u 1
    · simpa [gain,gain4] using (hf u 7 250 (by decide)).negate
    · simpa [gain,gain4] using (hc u 1).negate
  have r (i : Fin 4) : (rate i:ℝ) = 100*rate4 i := by
    fin_cases i <;> norm_num [rate,rate4]
  apply sum_h
  intro i
  apply (Holds.mul ((h j).mul (h i)))
  convert hf u (fac l * 100^(l+1)) ((100+rate j+rate i)^(l+1)) (by positivity) using 1
  rw [fac_eq]
  push_cast
  rw [r,r,show 100 + 100*rate4 j + 100*rate4 i = 100*(1+rate4 j+rate4 i) by ring,mul_pow]
  exact (mul_div_mul_right _ _ (by positivity : (100:ℝ)^(l+1) ≠ 0)).symm.trans
    (by rw [mul_comm (100^(l+1):ℝ)])

def T (u : ℝ) (j : Fin 4) (v : Bool) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun k l => seed (X u j) v k * W j l
  | n+1 => shiftMoment (u^2-3) (2*u) 1 2 (T u j v n)
def G (u s : ℝ) (j : Fin 4) (v : Bool) (n : ℕ) :=
  let f := shiftMoment (s+u^2) u 0 1
  f (f (T u j v n)) 0 0

theorem tab_h (u : ℝ) (j : Fin 4) (v : Bool) (n k l : ℕ) :
    Holds u (tab j v n k l) (T u j v n k l) := by
  induction n generalizing k l with
  | zero => rw [tab,T]; exact (mom_h u j v k).mul (wt_h u j l)
  | succ n ih =>
    rw [tab,T,shiftMoment]
    have a := (((hx u).mul (hx u)).sub (hc u 3)).mul (ih k l)
    have b := ((hc u 2).mul (hx u)).mul (ih (k+1) l)
    simpa only [Nat.cast_ofNat,sq,one_mul] using
      (((a.add b).add (ih (k+2) l)).add ((hc u 2).mul (ih k (l+1))))

theorem raise_h {s u : ℝ} {v : P} (h : Holds u v s) {f : ℕ → ℕ → P} {g : ℕ → ℕ → ℝ}
    (a : ∀ k l, Holds u (f k l) (g k l)) (k l : ℕ) :
    Holds u (raise v f k l) (shiftMoment (s+u^2) u 0 1 g k l) := by
  simp only [shiftMoment,zero_mul,add_zero,one_mul,sq]
  exact (((h.add ((hx u).mul (hx u))).mul (a k l)).add ((hx u).mul (a (k+1) l))).add (a k (l+1))

theorem gauss_h {s u : ℝ} {p : P} (h : Holds u p s) (j : Fin 4) (v : Bool) (n : ℕ) :
    Holds u (gauss p j v n) (G u s j v n) :=
  raise_h h (raise_h h (tab_h u j v n)) 0 0

end PlaneWave.Packed

namespace PlaneWave.Packed
set_option maxHeartbeats 3000000

def Mix (u : ℝ) (e : Fin 4 → ℝ) (a : ℝ) (f : Fin 4 → Bool → ℝ) : Prop :=
  commonDen u * a = ∑ j, rest u j * (f j false + e j * f j true)

variable {u a b : ℝ} {e : Fin 4 → ℝ} {f g : Fin 4 → Bool → ℝ}
theorem Mix.add (h : Mix u e a f) (i : Mix u e b g) :
    Mix u e (a+b) (fun j v => f j v + g j v) := by
  unfold Mix at *
  rw [mul_add,h,i,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem Mix.sub (h : Mix u e a f) (i : Mix u e b g) :
    Mix u e (a-b) (fun j v => f j v - g j v) := by
  unfold Mix at *
  rw [mul_sub,h,i,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem Mix.mul (r : ℝ) (h : Mix u e a f) :
    Mix u e (r*a) (fun j v => r*f j v) := by
  unfold Mix at *
  rw [mul_left_comm,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem shift_mix {t : ℕ → ℕ → ℝ} {w : Fin 4 → Bool → ℕ → ℕ → ℝ}
    (h : ∀ k l, Mix u e (t k l) (fun j v => w j v k l))
    (r s z y : ℝ) (k l : ℕ) :
    Mix u e (shiftMoment r s z y t k l) (fun j v => shiftMoment r s z y (w j v) k l) :=
  ((((h k l).mul r).add ((h (k+1) l).mul s)).add ((h (k+2) l).mul z)).add ((h k (l+1)).mul y)

theorem tab_mix (hu : 0 ≤ u) (e : Fin 4 → ℝ) (n k l : ℕ) :
    Mix u e (rationalTable u e n k l) (fun j v => T u j v n k l) := by
  induction n generalizing k l with
  | zero =>
    rw [Mix,rationalTable,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change commonDen u * (rationalMoment (X u j) (e j) k * W j l) =
      rest u j * (seed (X u j) false k * W j l + e j * (seed (X u j) true k * W j l))
    have xh : 0 ≤ X u j := by unfold X; have := rate_nonnegative j; positivity
    rw [rest_eq u j,Q]
    linear_combination rest u j * W j l * seed_eq xh (e j) k
  | succ n ih =>
    rw [rationalTable]
    exact shift_mix (w:=fun j v => T u j v n) ih _ _ _ _ k l

theorem gauss_mix (hu : 0 ≤ u) (e : Fin 4 → ℝ) (s : ℝ) (n : ℕ) :
    Mix u e (rationalGaussian s u e n) (fun j v => G u s j v n) := by
  let h := shiftMoment (s+u^2) u 0 1
  exact shift_mix (w:=fun j v => h (T u j v n))
    (shift_mix (w:=fun j v => T u j v n) (tab_mix hu e n) (s+u^2) u 0 1)
    (s+u^2) u 0 1 0 0

def measureRow (u p q r t : ℝ) (w : ℕ → ℝ) :=
  (1+blendPower u)*w 0 - p*(1/4*w 2) +
    q*(1/32*w 4-3/4*w 2-1/6*w 3) + r*(3/16*w 4+1/24*w 5) +
    t*(9/32*w 4+1/8*w 5+1/72*w 6)
def coeffRow (s u p q r t : ℝ) (j : Fin 4) (v : Bool) :=
  -(normCut s * rest u j * measureRow u p q r t (G u s j v))
def mainRow (s u p q r t : ℝ) :=
  commonDen u * ((1+blendPower u)*(5000/3617 * envCut (u^2) 25)) *
    (1-831/1000*p-212/100*q) + ∑ j, coeffRow s u p q r t j false

theorem cleared (hu : 0 ≤ u) (s p q r t : ℝ) (e : Fin 4 → ℝ) :
    commonDen u * gapRow s u (rationalGaussian s u e) p q r t =
      mainRow s u p q r t + ∑ j, e j * coeffRow s u p q r t j true := by
  have h := gauss_mix hu e s
  have m : Mix u e (measureRow u p q r t (rationalGaussian s u e))
      (fun j v => measureRow u p q r t (G u s j v)) :=
    (((((h 0).mul (1+blendPower u)).sub (((h 2).mul (1/4)).mul p)).add
      (((((h 4).mul (1/32)).sub ((h 2).mul (3/4))).sub ((h 3).mul (1/6))).mul q)).add
      ((((h 4).mul (3/16)).add ((h 5).mul (1/24))).mul r)).add
      (((((h 4).mul (9/32)).add ((h 5).mul (1/8))).add ((h 6).mul (1/72))).mul t)
  unfold mainRow
  rw [add_assoc,← Finset.sum_add_distrib]
  have z := m.mul (-normCut s)
  unfold Mix at z
  refine Eq.trans ?_ (congrArg (fun x => commonDen u * ((1+blendPower u)*
    (5000/3617 * envCut (u^2) 25)) * (1-831/1000*p-212/100*q) + x)
    (z.trans (Finset.sum_congr rfl ?_)))
  · unfold gapRow quarticForm measureRow
    ring
  · intro j _
    unfold coeffRow
    ring
end PlaneWave.Packed


namespace PlaneWave.Packed
set_option maxHeartbeats 2000000

theorem same_eq {u a b : ℝ} {v w : P} (h : Holds u v a) (g : Holds u w b)
    (e : same v w = true) : a = b := by
  obtain ⟨d,i,j,r,s,p,q,t,f⟩ := h.sub g
  simp only [same,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  have l := t.trans_lt e.2
  have rs := p.eq q (by omega) (by omega) e.1
  rw [rs,sub_self] at f
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (by positivity))

def listQ (d : ℕ) (l : List ℕ) : List ℚ≥0 := l.map fun i => (i:ℚ≥0)/d

theorem poly_h (u : ℝ) (l : List ℕ) {d : ℕ} (hd : 0 < d) :
    Holds u (poly l d) (coeffSum (listQ d l) u) := by
  have a : D u (horner l) l.sum (coeffSum (listQ d l) u * d) := by
    induction l with
    | nil => simp [horner,coeffSum,listQ,D.nil]
    | cons k t ih =>
      rw [horner,List.sum_cons]
      convert D.cons k ih using 1
      change (((((k:ℚ≥0)/d:ℚ≥0):ℝ)) + u * coeffSum (listQ d t) u) * d = _
      push_cast
      rw [add_mul,div_mul_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity)]
      ring
  exact ⟨hd,_,0,_,0,a,.nil,le_rfl,by simp [poly]⟩

def Block.toW (w : Block) (h : w.ok = true) : SquareWitness := by
  simp only [ok,decide_eq_true_eq] at h
  have := h.1
  have := h.2.1
  have := h.2.2.1
  have := h.2.2.2
  exact ⟨(w.r:ℚ≥0)/100000,(w.a:ℚ≥0)/w.d,(w.b:ℚ≥0)/w.d,
    (w.l.headD 0:ℚ≥0)/w.d,listQ w.d w.l.tail,by positivity,by positivity,by positivity⟩

theorem Block.holds (u : ℝ) (w : Block) (j : ℕ) (h : w.ok = true) :
    Holds u (w.pack j) (squareBlock (w.toW h) j u) := by
  have hs := h
  simp only [ok,decide_eq_true_eq] at hs
  have q := poly_h u w.l hs.1
  have l : w.l = w.l.headD 0 :: w.l.tail := by
    cases e : w.l with
    | nil => simp [e] at hs
    | cons => rfl
  have eq : coeffSum (listQ w.d w.l) u =
      ((w.l.headD 0:ℚ≥0)/w.d:ℚ≥0) + u * coeffSum (listQ w.d w.l.tail) u := by
    conv => lhs; rw [l]
    rfl
  rw [eq] at q
  have a := ((hx u).pow j).mul ((hf u w.a _ hs.1).add ((hx u).mul (hf u w.b _ hs.1)))
  have b := (((hx u).sub (hf u w.r unit (by decide))).pow 2).mul q
  unfold squareBlock toW
  simp only
  push_cast
  rw [mul_comm (↑w.b / ↑w.d : ℝ) u]
  simpa only [unit,Nat.cast_ofNat,NNRat.cast_div,NNRat.cast_natCast] using a.add b

end PlaneWave.Packed

namespace PlaneWave.Packed
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

structure Matches (a : Params) (s p q r t : ℝ) : Prop where
  hs : ∀ u, Holds u a.s s
  hb : ∀ u, Holds u a.b (normCut s)
  hp : ∀ u, Holds u a.z1 p
  hq : ∀ u, Holds u a.z2 q
  hr : ∀ u, Holds u a.z3 r
  ht : ∀ u, Holds u a.z4 t
variable {a : Params} {s p q r t : ℝ}

theorem Matches.comp_h (h : Matches a s p q r t) (u : ℝ) (j : Fin 4) (v : Bool) :
    Holds u (comp a j v) (coeffRow s u p q r t j v) := by
  have m := gauss_h (h.hs u) j v
  have w : Holds u blendW (1+blendPower u) := by
    convert (hc u 1).add (((hf u 2 5 (by decide)).mul (hx u)).pow 12) using 1
    unfold blendPower
    push_cast
    ring
  have F (k l n : ℕ) (hl : 0 < l) := (hf u k l hl).mul (m n)
  apply Holds.negate
  apply Holds.mul ((h.hb u).mul (rest_h u j))
  have A := (w.mul (m 0)).sub ((h.hp u).mul (F 1 4 2 (by decide)))
  have B := (h.hq u).mul (((F 1 32 4 (by decide)).sub (F 3 4 2 (by decide))).sub (F 1 6 3 (by decide)))
  have C := (h.hr u).mul ((F 3 16 4 (by decide)).add (F 1 24 5 (by decide)))
  have L := (h.ht u).mul (((F 9 32 4 (by decide)).add (F 1 8 5 (by decide))).add (F 1 72 6 (by decide)))
  simpa only [Nat.cast_one,Nat.cast_ofNat] using ((A.add B).add C).add L

theorem Matches.const_h (h : Matches a s p q r t) (u : ℝ) :
    Holds u (const a) (mainRow s u p q r t) := by
  have B := ((hc u 1).sub ((hf u 831 1000 (by decide)).mul (h.hp u))).sub
    ((hf u 212 100 (by decide)).mul (h.hq u))
  have C : Holds u total (commonDen u) := prod_h (den_h u)
  have L := sum_h (fun j => h.comp_h u j false)
  simpa only [Nat.cast_one,Nat.cast_ofNat] using ((C.mul (major_h u)).mul B).add L

def plusList (a : Params) (j : Fin 4) := listQ (slopes a j).d (slopes a j).lo
def minusList (a : Params) (j : Fin 4) := listQ (slopes a j).d (slopes a j).hi

theorem sound {R S : ℕ} (test : check a R S = true) (h : Matches a s p q r t) :
    rowIdentity s p q r t := by
  let f := residual a
  let w := make 62 R (low f)
  let z := make 26 S (high f)
  simp only [check,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨⟨⟨c0,c1⟩,c2⟩,c3⟩,hw⟩,hz⟩,last⟩ := test
  have ct (j : Fin 4) : slopeOK a j = true := by
    fin_cases j
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  simp only [slopeOK,Bool.and_eq_true,decide_eq_true_eq] at ct
  refine ⟨⟨w.toW hw,z.toW hz,plusList a,minusList a⟩,?_⟩
  intro u hu e
  have m (j : Fin 4) : Holds u (slopes a j).negP (coeffSum (minusList a j) u) :=
    poly_h u _ (ct j).1
  have g (j : Fin 4) : coeffRow s u p q r t j true =
      coeffSum (plusList a j) u - coeffSum (minusList a j) u :=
    same_eq (h.comp_h u j true) ((poly_h u _ (ct j).1).sub (m j)) (ct j).2
  have l := (h.const_h u).sub ((hc u 8105503).mul (sum_h m))
  have eq := same_eq l ((w.holds u 62 hw).add (((hx u).pow 80).mul (z.holds u 26 hz))) last
  rw [cleared hu]
  simp only [rowSum,g]
  rw [← eq]
  push_cast
  rw [sub_add_eq_add_sub,add_sub_assoc,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

end PlaneWave.Packed
