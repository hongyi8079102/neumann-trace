import ShellCoercive

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Upper Filter Topology Coercive
set_option maxHeartbeats 1700000

theorem cross_prod_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : Measure X) (b : Measure Y) [SFinite a] [SFinite b] (F : (X × Y) × (X × Y) → ℝ) :
    (∫ z, F z ∂(a.prod b).prod (a.prod b)) =
    ∫ z, F ((z.1.1,z.2.1),(z.1.2,z.2.2)) ∂(a.prod a).prod (b.prod b) := by
  let E : ((X × X) × (Y × Y)) ≃ᵐ ((X × Y) × (X × Y)) :=
    ⟨⟨fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),
      fun _ => rfl,fun _ => rfl⟩,by change Measurable (fun z : (X × X) × (Y × Y) => ((z.1.1,z.2.1),(z.1.2,z.2.2)));fun_prop,
      by change Measurable (fun z : (X × Y) × (X × Y) => ((z.1.1,z.2.1),(z.1.2,z.2.2)));fun_prop⟩
  have p : MeasurePreserving E ((a.prod a).prod (b.prod b)) ((a.prod b).prod (a.prod b)) := by
    have u := (measurePreserving_prodAssoc a a b).prod (MeasurePreserving.id b)
    have v := ((MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ:=a) (ν:=b))).prod
      (MeasurePreserving.id b)
    have w := (measurePreserving_prodAssoc a b a).symm.prod (MeasurePreserving.id b)
    exact (measurePreserving_prodAssoc (a.prod b) a b).comp (w.comp (v.comp
      (u.comp (measurePreserving_prodAssoc (a.prod a) b b).symm)))
  exact (p.integral_comp' F).symm

variable {d : ℕ}
abbrev angularVol (d : ℕ) := (surface d).prod (surface d)
def orbit (y : ℝ) (f : ShellField d) (z : Pair) :=
  ∫ u, shellPair (shellRadius d z.1) (shellRadius d z.2)
    (gaussianDistance (shellRate d y)) u * (f (z.1,u.1) * f (z.2,u.2)) ∂angularVol d

theorem orbit_cont {f : ℝ × Dir d → ℝ} (cf : Continuous f) (y : ℝ) :
    Continuous (orbit y f) := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  unfold orbit
  simp_rw [← setIntegral_univ (μ:=angularVol d)]
  apply continuous_parametric_integral_of_continuous _ isCompact_univ
  unfold Function.uncurry shellPair gaussianDistance shellRadius
  fun_prop

def radialPart (f : ShellField d) : ShellField d :=
  fun x => (∫ v, f (x.1,v) ∂surface d) / (surface d).real univ

theorem radialPart_cont {f : ℝ × Dir d → ℝ} (cf : Continuous f) :
    Continuous (radialPart f) := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h : Continuous (fun s => ∫ v, f (s,v) ∂surface d) := by
    simp_rw [← setIntegral_univ (μ:=surface d)]
    apply continuous_parametric_integral_of_continuous _ isCompact_univ
    exact cf
  exact (h.comp continuous_fst).div_const _

theorem area_pos (d : ℕ) [NeZero d] : 0 < (surface d).real univ := by
  rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin]
  exact mul_pos (dim_pos d) (ball_positive d)

theorem radialPart_mass [NeZero d] (f : ShellField d) (s : ℝ) :
    (∫ v, radialPart f (s,v) ∂surface d) = ∫ v, f (s,v) ∂surface d := by
  simp only [radialPart,integral_const,smul_eq_mul,mul_div_cancel₀ _ (area_pos d).ne']

theorem radialPart_nonneg {f : ℝ × Dir d → ℝ} (h : ∀ x, 0 ≤ f x) (z) : 0 ≤ radialPart f z :=
  div_nonneg (integral_nonneg fun _ => h _) measureReal_nonneg

theorem orbit_split [NeZero d] {f : ℝ × Dir d → ℝ} (cf : Continuous f) (y : ℝ) (z : Pair) :
    orbit y f z = orbit y (radialPart f) z + orbit y (f-radialPart f) z := by
  haveI : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let r := shellRadius d z.1
  let t := shellRadius d z.2
  let F := gaussianDistance (shellRate d y)
  have c : Continuous F := by unfold F gaussianDistance;fun_prop
  let k := shellPair (d:=d) r t F
  have ck : Continuous k := shell_cont c r t
  let p : Dir d := ⟨EuclideanSpace.single 0 1,by simp⟩
  let a := radialPart f (z.1,p)
  let b := radialPart f (z.2,p)
  let h : ℝ × Dir d → ℝ := f - radialPart f
  have ch : Continuous h := cf.sub (radialPart_cont cf)
  have d0 (s : ℝ) : (∫ u, h (s,u) ∂surface d) = 0 := by
    have i : Continuous (fun u => f (s,u)) := cf.comp (continuous_const.prodMk continuous_id)
    have j : Continuous (fun u => radialPart f (s,u)) :=
      (radialPart_cont cf).comp (continuous_const.prodMk continuous_id)
    simp only [h,Pi.sub_apply,integral_sub (compact_int i) (compact_int j),radialPart_mass,sub_self]
  have e (s : ℝ) : (∫ u, k u * h (s,u.1) ∂angularVol d) = 0 := by
    have l : Continuous (fun u => h (s,u)) := ch.comp (continuous_const.prodMk continuous_id)
    rw [show k = shellPair r t F from rfl,shell_marginal c r t p l,d0,mul_zero]
  have q : (∫ u, k u * h (z.2,u.2) ∂angularVol d) = 0 := by
    rw [← integral_prod_swap]
    refine Eq.trans (integral_congr_ae ?_) (e z.2)
    exact Eventually.of_forall fun u => congrArg (· * h (z.2,u.1)) (shell_swap F r t u.2 u.1)
  let A := fun u => k u * (a*b)
  let B := fun u => k u * (h (z.1,u.1)*h (z.2,u.2))
  let C := fun u => (k u * h (z.1,u.1))*b
  let D := fun u => (k u * h (z.2,u.2))*a
  have ic : Continuous C := by unfold C; fun_prop
  have ia : Continuous A := by unfold A; fun_prop
  have ib : Continuous B := by unfold B; fun_prop
  have id' : Continuous D := by unfold D; fun_prop
  have j : orbit y f z = ∫ u, A u+B u+C u+D u ∂angularVol d := by
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    change k u * (f (z.1,u.1)*f (z.2,u.2)) = _
    simp only [A,B,C,D,h,a,b,Pi.sub_apply,radialPart]
    ring
  rw [j,integral_add (compact_int ((ia.add ib).add ic)) (compact_int id'),
    integral_add (compact_int (ia.add ib)) (compact_int ic),integral_add (compact_int ia) (compact_int ib)]
  unfold C D
  rw [integral_mul_const b,integral_mul_const a,e,q,zero_mul,zero_mul,add_zero,add_zero]
  rfl

end PlaneWave
