import TrialCode
import PackedIntegral
import MomentTarget
noncomputable section
namespace GlobalDual
open PlaneWave.Packed Upper MeasureTheory Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def evaluate : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (a,b)::xs, s => ((a:ℝ)-b) + s*evaluate xs s

def candidate (s : ℝ) := evaluate digits s * (1/(10^90:ℕ):ℝ)

theorem evaluate_cont (xs : List (ℕ × ℕ)) : Continuous (evaluate xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons z xs ih =>
    exact continuous_const.add (continuous_id.mul ih)

theorem candidate_cont : Continuous candidate :=
  (evaluate_cont digits).mul continuous_const

theorem encode_sound (xs : List (ℕ × ℕ)) (s : ℝ) :
    Holds s (encode xs) (evaluate xs s) := by
  induction xs with
  | nil => simpa [encode,evaluate] using hc s 0
  | cons z xs ih =>
    exact ((hc s z.1).sub (hc s z.2)).add ((hx s).mul ih)

theorem candidate_sound (s : ℝ) : Holds s trialCode (candidate s) :=
  by simpa only [candidate,trialCode,Nat.cast_one] using (encode_sound digits s).mul (hf s 1 (10^90) (by decide))

theorem norm_check : checkIntegral normCode 117 4 320 2 1 = true := by decide +kernel

theorem candidate_norm : massSq (active candidate) ≤ 2 := by
  have h (s : ℝ) : Holds s normCode (candidate s ^ 2) := by
    rw [sq]
    exact (candidate_sound s).mul (candidate_sound s)
  have e := integral_le h (by decide) (by decide) norm_check
  have r : (fun s => active candidate s ^ 2) =
      (Ioi (1/5:ℝ)).indicator (fun s => candidate s ^ 2) := by
    ext s
    by_cases p : s ∈ Ioi (1/5:ℝ)
    · simp only [active,indicator_of_mem p]
    · rw [active,indicator_of_notMem p,indicator_of_notMem p];norm_num
  rw [massSq,r,μ₁,setIntegral_indicator measurableSet_Ioi,
    show window ∩ Ioi (1/5:ℝ) = Ioc (4/20) (320/20) by
      ext s; simp only [window,mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc];constructor <;>
        intro k <;> constructor <;> first | linarith [k.1.1,k.1.2,k.2] | linarith [k.1,k.2] | constructor <;> linarith [k.1,k.2]]
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using e

end GlobalDual
