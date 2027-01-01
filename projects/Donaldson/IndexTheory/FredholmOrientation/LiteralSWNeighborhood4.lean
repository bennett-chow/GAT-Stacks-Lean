import IndexTheory.FredholmOrientation.CompactQuadraticNeighborhood
import IndexTheory.Index.SWCurvatureCalculus4
import IndexTheory.Index.RoughH4NamedIndex4
import IndexTheory.Index.QuadraticCircleCompatibility4
import IndexTheory.Index.CoulombBanach4
import Mathlib.Tactic.Linter

/-! Literal closed four-dimensional spin-c SW field, for each supplied
Coulomb inverse. All analytic premises of the generic orientation theorem
are discharged by the original named Fredholm family and compact quadratic
producer. No moduli atlas, regular-value or orientation input is involved.
The exact inherited normed-space dictionaries are read from producer types,
as in Pro's existing literal shape adapters. All returned expressions are
ordinary applications of kernel-checked theorems. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.LiteralSWNeighborhood4

open scoped ContDiff

private theorem originalNormedTower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance

open Lean Meta Elab Term in
elab "storedLiteralS06% " ct:term " on " gt:term " symmetric " st:term
    " compact " kt:term " invariant " it:term
    " complete " pct:term "," ect:term " spinor " ut:term
    " complex " ent:term "," fnt:term " fredholm " ft:term : term => do
  let hc ← elabTerm ct none
  let hg ← elabTerm gt none
  let hs ← elabTerm st none
  let hk ← elabTerm kt none
  let hi ← elabTerm it none
  let pc ← elabTerm pct none
  let ec ← elabTerm ect none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let hFred ← elabTerm ft none
  let ty ← whnf (← inferType hc)
  unless ty.isAppOfArity ``And 2 do throwError "Expected original curvature calculus"
  let c1 := ty.getAppArgs[0]!
  let c2 := ty.getAppArgs[1]!.getAppArgs[0]!
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && c2.isAppOfArity ``ContDiff 10 &&
      cg.isAppOfArity ``ContDiff 10 do throwError "Expected original smooth maps"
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
  unless as1.size > 3 && as2.size > 1 do throwError "Expected quadratic and affine formulas"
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
  let etower := mkAppN (mkConst ``originalNormedTower [ue]) #[E,ng[3]!,en]
  let ftower := mkAppN (mkConst ``originalNormedTower [uf]) #[F,ag[6]!,fn]
  withLocalDeclD `p P fun p => do
    withLocalDeclD `v E fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,p,v]
      let mut value := (mkApp G pair).headBeta
      while value.isApp && value.getAppFn.isLambda do value := value.headBeta
      let d := value.appFn!.getAppArgs.back!
      let dty ← inferType d
      unless dty.isAppOfArity ``ContinuousLinearMap 13 do
        throwError "Expected the SAME named complex Dirac operator"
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
      let df := mkApp hFred d.getAppArgs.back!
      let dft ← whnf (← inferType df)
      unless dft.isAppOfArity ``And 2 do throwError "Expected original named Fredholm/index facts"
      let dp := mkAppN (mkConst ``And.left) #[dft.getAppArgs[0]!,dft.getAppArgs[1]!,df]
      let hD ← mkLambdaFVars #[p] dp
      let h1 ← mkEqRefl f1
      let hG ← mkEqRefl G
      let result := mkAppN (mkConst ``CompactQuadraticNeighborhood.kernelOrientationNear [up,ue,uf,uz])
        #[P,E,F,Z,ng[2]!,ns[6]!,pc,ng[3]!,en,ns[7]!,etower,ec,
          ag[6]!,fn,ag[7]!,ftower,a1[6]!,a1[7]!,G,f1,D,L,B,c,u,hG,h1,hg,hs,hi,hD,hk]
      synthesizeSyntheticMVarsNoPostponing
      let result ← instantiateMVars result
      if result.hasLooseBVars || result.hasMVar then throwError "Unexpected unresolved literal expression"
      if (result.abstract #[p,v]).hasLooseBVars then
        throwError "The literal family still depends on a temporary extraction variable"
      return result

open Lean Meta Elab Command in
elab "define_literal_zero_s06" : command => liftTermElabM do
  let ns ← getCurrNamespace
  let source ← getConstInfo (ns ++ `positive_kernelOrientationNear_of_hodge_inverse)
  let levels := source.levelParams.map Level.param
  let mkZero := fun T : Expr => do
    let level ← getDecLevel T
    let inst ← synthInstance (mkApp (mkConst ``Zero [level]) T)
    return mkAppN (mkConst ``Zero.zero [level]) #[T, inst]
  let (fieldType, fieldValue, proofType, proofValue) ← forallTelescope source.type fun xs field => do
    unless xs.size ≥ 2 do throwError "Expected the original background and spinor"
    let geometry := xs.extract 0 (xs.size - 2)
    let beta := xs[xs.size - 2]!
    let baseSpinor := xs.back!
    let zb ← mkZero (← inferType beta)
    let zu ← mkZero (← inferType baseSpinor)
    let fieldZero := field.replaceFVars #[beta, baseSpinor] #[zb, zu]
    let target := mkAppN (mkConst (ns ++ `ZeroField) levels) geometry
    let proof := mkAppN (mkConst source.name levels) (geometry ++ #[zb, zu])
    return (← mkForallFVars geometry (mkSort Level.zero), ← mkLambdaFVars geometry fieldZero,
      ← mkForallFVars geometry target, ← mkLambdaFVars geometry proof)
  for e in [fieldType, fieldValue, proofType, proofValue] do
    if e.hasFVar || e.hasMVar || e.hasLooseBVars then throwError "Zero specialization is not closed"
  addDecl (.defnDecl {name := ns ++ `ZeroField, levelParams := source.levelParams, type := fieldType, value := fieldValue, hints := .regular 0, safety := .safe})
  addDecl (.thmDecl {name := ns ++ `positive_zero_kernelOrientationNear_of_hodge_inverse, levelParams := source.levelParams, type := proofType, value := proofValue})

open Bundle Set DifferentialGeometry
open IndexTheory.Index
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DeterminantCurvatureDescent4
open DeterminantCurvatureVariation4 SmoothDPlus4
open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [hTopH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [hTopM : TopologicalSpace M] [hChart : ChartedSpace H M] [hMan : IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hBoundaryMan : BoundarylessManifold I M] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hSigma : SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [hFiniteJ : Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [hFiniteJ0 : Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

open Lean Meta Elab Term in
elab "literalS06Package% " proof:term : term => do
  let value ← elabTerm proof none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let type ← inferType value
  unless ← isProp type do throwError "Expected a proved literal proposition"
  let prop := mkSort Level.zero
  let pred := Expr.lam `P prop (.bvar 0) BinderInfo.default
  mkAppOptM ``Subtype.mk #[some prop, some pred, some type, some value]

-- These are exactly the original geometry parameters. Explicit inclusion avoids
-- the frontend's uncached section-variable scan of the large literal DAG;
-- the required unusedArguments linter still checks the resulting declarations.
include H hTopH I M hTopM hChart hMan hBoundary hBoundaryMan hT2 hCompact hSigma
  ι C g q hm hq J hFiniteJ ρ a b ha hb κ Q J₀ hFiniteJ0 σ a₀ b₀ ha₀ hb₀

/-- Retain the exact proposition and its original kernel-checked proof together.
This prevents repeated expansion of the inherited operator dictionaries. -/
private def literalPackage
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) : {p : Prop // p} :=
  literalS06Package% (
  storedLiteralS06%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    symmetric ((QuadraticCompletedRange4.exists_unique_closedPolarizationH3
      (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose_spec.1.2.2)
    compact ((QuadraticDerivativeCompact4.factorization_and_compactness
      (C := C) g q hm hq ρ a b ha hb).2)
    invariant (fun (z : Circle) v => QuadraticClosedCircle4.quadratic_circle
      (C := C) g q hm hq ρ a b ha hb z v)
    complete (CoulombBanach4.K4CompleteSpace Q σ a₀ b₀ ha₀ hb₀),
      (HermitianSectionH4.h4Complete
        (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace,
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
    fredholm (RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb))

/-- The original literal field statement, including both inverse laws. -/
def Field
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) : Prop :=
  (literalPackage C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u).val

/-- The continuous field for the original literal operators. -/
theorem positive_kernelOrientationNear_of_hodge_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    Field C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u :=
  (literalPackage C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u).property

-- The zero specialization is generated from the original geometry telescope.
-- Both declaration types keep the exact named proposition; the kernel checks
-- application of the same primary proof to the synthesized original zeros.
-- audit-export: ZeroField
-- audit-export: positive_zero_kernelOrientationNear_of_hodge_inverse
define_literal_zero_s06

end IndexTheory.FredholmOrientation.LiteralSWNeighborhood4

#lint- only unusedArguments simpNF checkType synTaut
