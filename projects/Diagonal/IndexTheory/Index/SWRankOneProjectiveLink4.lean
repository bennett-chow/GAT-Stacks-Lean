import IndexTheory.Index.RankOneProjectiveLink
import IndexTheory.Index.SWRegularReducible4
import IndexTheory.Index.QuadraticCircleCompatibility4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWRankOneProjectiveLink4
open scoped ContDiff
private theorem originalTower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance
private theorem originalNormedTower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance
private theorem affine_value {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z) (c η : Z) :
    -(c+L (T3 (-η-c)))=η := by
  have h := congrArg (fun A : Z →L[ℝ] Z => A (-η-c)) hr
  change L (T3 (-η-c))=(-η-c) at h
  rw [h]
  abel
private abbrev actual_zero_link_package {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v) :=
  fun (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P) (η : Z)
    (hD : Function.Surjective (D (T3 (-η-c))))
    (hfinite : FiniteDimensional ℂ (D (T3 (-η-c))).ker)
    (hdim : (Module.finrank ℂ (D (T3 (-η-c))).ker : ℤ)=1) =>
      RankOneProjectiveLink.exists_projective_zero_link G f1 D L B c u hG hf1 hg hB hinv
        T3 hr hl (T3 (-η-c)) η (affine_value L T3 hr c η) hD hfinite hdim

open Lean Meta Elab Term in
elab "storedActualZeroLink% " ct:term " on " gt:term " symmetric " st:term " invariant " it:term
    " complete " pct:term "," ect:term "," fct:term " spinor " ut:term
    " complex " ent:term "," fnt:term : term => do
  let hc ← elabTerm ct none
  let hg ← elabTerm gt none
  let hs ← elabTerm st none
  let hi ← elabTerm it none
  let pc ← elabTerm pct none
  let ec ← elabTerm ect none
  let fc ← elabTerm fct none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let ty ← whnf (← inferType hc)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual curvature calculus"
  let c1 := ty.getAppArgs[0]!
  let c2 := ty.getAppArgs[1]!.getAppArgs[0]!
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && c2.isAppOfArity ``ContDiff 10 &&
      cg.isAppOfArity ``ContDiff 10 do throwError "Expected actual original-carrier maps"
  let a1 := c1.getAppArgs
  let a2 := c2.getAppArgs
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let ns := ag[4]!.getAppArgs
  let f1 := a1[9]!
  let f2 := a2[9]!
  let as1 := f1.getAppArgs
  let as2 := f2.getAppArgs
  unless as1.size > 3 && as2.size > 1 do throwError "Expected actual quadratic and affine formulas"
  let L := as2[as2.size-2]!
  let c := as2.back!
  let B := as1[as1.size-3]!
  let G := ag[9]!
  let P := prod[0]!
  let E := prod[1]!
  let F := ag[5]!
  let Z := a1[5]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let uz ← getDecLevel Z
  let etower := mkAppN (mkConst ``originalTower [ue]) #[E,ng[3]!,en]
  let ftower := mkAppN (mkConst ``originalNormedTower [uf]) #[F,ag[6]!,fn]
  withLocalDeclD `p P fun p => do
    withLocalDeclD `v E fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,p,v]
      let mut value := (mkApp G pair).headBeta
      while value.isApp && value.getAppFn.isLambda do value := value.headBeta
      let d := value.appFn!.getAppArgs.back!
      let dty ← inferType d
      unless dty.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected SAME named complex D"
      let reducePair := fun e =>
        match e with
        | .proj ``Prod 0 pair =>
          if pair.isAppOfArity ``Prod.mk 4 then some pair.getAppArgs[2]! else none
        | _ =>
          if e.isAppOfArity ``Prod.fst 3 && e.getAppArgs[2]!.isAppOfArity ``Prod.mk 4 then
            some e.getAppArgs[2]!.getAppArgs[2]!
          else none
      let d := ((d.replace reducePair).replace reducePair).replace reducePair
      let D ← mkLambdaFVars #[p] d
      let h1 ← mkEqRefl f1
      let hG ← mkEqRefl G
      return mkAppN (mkConst ``actual_zero_link_package [up,ue,uf,uz])
        #[P,E,F,Z,ng[2]!,ns[6]!,pc,ng[3]!,en,ns[7]!,etower,ec,
          ag[6]!,fn,ag[7]!,ftower,fc,a1[6]!,a1[7]!,G,f1,D,L,B,c,u,hG,h1,hg,hs,hi]

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DeterminantCurvatureDescent4
open DeterminantCurvatureVariation4 SmoothDPlus4
open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

variable {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- Actual nonlinear radial link in complex kernel dimension one has the
existing genuine CP0 carrier. Actual T3, onto SAME named Dirac, finite kernel
and dimension one are explicit here and discharged by the regular consumer.
No entire oriented boundary or fundamental-class identification is inferred. -/
abbrev positive_reducible_CPZero_link_of_hodge_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedActualZeroLink%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    symmetric ((QuadraticCompletedRange4.exists_unique_closedPolarizationH3
      (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose_spec.1.2.2)
    invariant (fun (z : Circle) v => QuadraticClosedCircle4.quadratic_circle
      (C := C) g q hm hq ρ a b ha hb z v)
    complete (CoulombBanach4.K4CompleteSpace Q σ a₀ b₀ ha₀ hb₀),
      (HermitianSectionH4.h4Complete
        (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      (HermitianSectionH3.h3Complete
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
end IndexTheory.Index.SWRankOneProjectiveLink4
#lint- only unusedArguments simpNF synTaut
