import Batch0
import Row10
import Row11
import Row12
import Row13
import Row14
import Row20
import Row21
import Row22
import Row23
import Row24
import Row31
import Row32
import Row33
import Row34
import Batch3
import PackedProof
noncomputable section
namespace PlaneWave
open Packed MeasureTheory Upper
set_option maxHeartbeats 3600000

theorem packed_frac {p q : ℕ} {z : ℝ} (hp : 0 < q) (e : z = (p:ℝ)/q) :
    ∀ u, Packed.Holds u (frac p q) z :=
  fun u => e.symm ▸ hf u p q hp

theorem normal_0 : ∀ u, Packed.Holds u (frac 90069743309022381472450740021395226281180691966780896853131095041138139787661
    14554761173271265022462803575074679290924072265625000000000000000000000000000) (normCut 0.23304) := by
  refine packed_frac ?_ ?_
  · decide
  norm_num [normCut,expCut,Mass.M,Finset.sum_range_succ,Nat.factorial]

theorem normal_1 : ∀ u, Packed.Holds u (frac 96772598004094567816300462096260555743838953393616797604841661198053094150373864735561
    15651408943007456829094169860810330525903360000000000000000000000000000000000000000000) (normCut 0.23367) := by
  refine packed_frac ?_ ?_
  · decide
  norm_num [normCut,expCut,Mass.M,Finset.sum_range_succ,Nat.factorial]

theorem normal_2 : ∀ u, Packed.Holds u (frac 92353243006452559751157699089496267974224973546663413207257309733017994550740089
    14950758160633565633649805875947468040976562500000000000000000000000000000000000) (normCut 0.23436) := by
  refine packed_frac ?_ ?_
  · decide
  norm_num [normCut,expCut,Mass.M,Finset.sum_range_succ,Nat.factorial]

theorem normal_3 : ∀ u, Packed.Holds u (frac 96894608327942325177201143309664748574116279481239855974391209959596012637329620439761
    15698167514972887137321704176766884700469760000000000000000000000000000000000000000000) (normCut 0.23493) := by
  refine packed_frac ?_ ?_
  · decide
  norm_num [normCut,expCut,Mass.M,Finset.sum_range_succ,Nat.factorial]

theorem global_done : globalIdentities := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨sound test00 ?_, sound test01 ?_, sound test02 ?_, sound test03 ?_, sound test04 ?_⟩
    all_goals
      refine ⟨?_,normal_0,?_,?_,?_,?_⟩
      all_goals
        refine packed_frac ?_ ?_
        · decide
        norm_num
  · refine ⟨sound test10 ?_, sound test11 ?_, sound test12 ?_, sound test13 ?_, sound test14 ?_⟩
    all_goals
      refine ⟨?_,normal_1,?_,?_,?_,?_⟩
      all_goals
        refine packed_frac ?_ ?_
        · decide
        norm_num
  · refine ⟨sound test20 ?_, sound test21 ?_, sound test22 ?_, sound test23 ?_, sound test24 ?_⟩
    all_goals
      refine ⟨?_,normal_2,?_,?_,?_,?_⟩
      all_goals
        refine packed_frac ?_ ?_
        · decide
        norm_num
  · refine ⟨sound test30 ?_, sound test31 ?_, sound test32 ?_, sound test33 ?_, sound test34 ?_⟩
    all_goals
      refine ⟨?_,normal_3,?_,?_,?_,?_⟩
      all_goals
        refine packed_frac ?_ ?_
        · decide
        norm_num

theorem lens_high {d : ℕ} (hd : 42 ≤ d) : LensEstimate d := by
  have h := scalar_of_identities global_done
  unfold scalarBands at h
  simp only [scalar_band_iff] at h
  haveI : NeZero d := ⟨by omega⟩
  exact lens_of_checks (by omega) (fun _ => by omega) (fun _ => high_of_bands h d hd)

theorem count_high {d : ℕ} (hd : 42 ≤ d) {Ω : Set (E d)} (a : Admissible Ω)
    {R : ℝ} (hr : 0 < R) : 3617/5000 * (weyl Ω * R^d) < (neumannCount Ω R : ℝ) :=
  high_count_of_identities global_done hd a hr

theorem trace_high {d : ℕ} (hd : 42 ≤ d) {Ω : Set (E d)} (a : Admissible Ω) :
    3617/5000 < bestRatio Ω := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : IsProbabilityMeasure (spatial Ω) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (a.1.measure_pos volume a.2.1).ne' a.2.2.1.measure_lt_top.ne
  have h : 2 ≤ d := by omega
  exact best_of_average Ω weight (weight_measurable d)
    (fun p hp => (weight_support p hp).trans_le (radius_range d).2)
    (open_average h Ω a.1 a.2.1 a.2.2.1.measure_lt_top.ne
      (heat_estimate h a.1 a.2.1 a.2.2.1) (lens_high hd))

theorem both_after_high
    (finite : ∀ d : ℕ, 4 ≤ d → d ≤ 41 → Covered (scalarTest d) 0 d)
    (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d)) (rad : SoftRadial) (num : witnessBound) :
    CountingClaim ∧ TraceClaim :=
  both_of_global finite global_done geo rad num

end PlaneWave
