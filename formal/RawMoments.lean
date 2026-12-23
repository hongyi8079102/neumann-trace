import ConvolutionCode
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Set
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

abbrev ν : Measure ℝ := volume.restrict (Ioc (1/5:ℝ) 16)
def moment (k : ℕ) := ∫ t, t^k*candidate t ∂ν

theorem raw_eq (k : ℕ) (l : k ≤ 160) :
    moment k * ((common 220 * trialCode.d:ℕ):ℝ) = (rawPos k:ℝ) - rawNeg k := by
  have a : fitsCode trialCode 59 := by unfold fitsCode;decide +kernel
  have e (t : ℝ) : (trialCode.d:ℝ) * (t^k*candidate t) =
      t^k*readPoly 59 trialCode.p t - t^k*readPoly 59 trialCode.n t := by
    rw [← mul_sub,← decode (candidate_sound t) a]
    ring
  have z (p : ℕ) := prim_eq (N:=220) (k:=k) (n:=59) (by omega) p 4 320 (by decide)
  have i (p : ℕ) : Integrable (fun t => t^k*readPoly 59 p t) ν :=
    IntegrableOn.mono_set (((continuous_id.pow k).mul (read_cont 59 p)).continuousOn.integrableOn_compact
      isCompact_Icc) Ioc_subset_Icc_self
  simp only [show ((4:ℕ):ℝ)/20 = 1/5 by norm_num,show ((320:ℕ):ℝ)/20 = 16 by norm_num] at z
  rw [moment,Nat.cast_mul,mul_comm, mul_assoc,← integral_const_mul]
  simp_rw [e]
  rw [integral_sub (i _) (i _),mul_sub,ν,z,z]
  simp only [rawPos,rawNeg,Nat.cast_add]
  ring

theorem raw_sound (s : ℝ) {k : ℕ} (l : k ≤ 160) : Holds s (raw k) (moment k) :=
  ⟨Nat.mul_pos (by rw [common,fac_eq];positivity) (candidate_sound s).1,
    _,_,_,_,D.num s (rawPos k),D.num s (rawNeg k),le_rfl,raw_eq k l⟩

theorem alt_sound {s a : ℝ} {v : P} (h : Holds s v a) (i : ℕ) :
    Holds s (alt i v) ((-1)^i * a) := by
  unfold alt
  split
  next e =>
    rw [Even.neg_one_pow (Nat.even_iff.mpr (beq_iff_eq.mp e)),one_mul]
    exact h
  next e =>
    rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp (mt beq_iff_eq.mpr e))),neg_one_mul]
    exact h.negate

def partRow (s : ℝ) (n b m : ℕ) :=
  ∑ i ∈ Finset.range m, s^(m-1-i) * ((-1)^i * ((n.choose i:ℝ) * moment (i+b)))

theorem row_sound (s : ℝ) (n b : ℕ) (h : n+b ≤ 160) (m : ℕ) (l : m ≤ n+1) :
    Holds s (row n b m) (partRow s n b m) := by
  induction m with
  | zero => simpa [partRow,row] using hc s 0
  | succ m ih =>
    have e : partRow s n b (m+1) =
        s*partRow s n b m + (-1)^m*((n.choose m:ℝ)*moment (m+b)) := by
      unfold partRow
      rw [Finset.sum_range_succ,Finset.mul_sum,Nat.add_sub_cancel,tsub_self,pow_zero,one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show m-i = m-1-i+1 by omega,pow_succ']
      ring
    rw [e,row,show n.choose m = chooseN n m by
      rw [chooseN,fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega)]]
    exact ((hx s).mul (ih (by omega))).add
      (alt_sound ((hc s _).mul (raw_sound s (by omega))) m)

end GlobalDual
