import IndexTheory.Index.LiteralShapeNonpositivityNear
import IndexTheory.Index.SWReducibleExcisionGraph4
import IndexTheory.Index.SWCommonRegularValues4
import IndexTheory.Index.SWRegularReducible4
import IndexTheory.Index.SWIrreducibleManifold4
import Mathlib.Tactic.Linter

/-! Near version: identical to `ActualSWIndexNonpositivity4`, except that the literal shapes are
fed into `LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes`. So S06 is required
only near compact subsets of the irreducible locus (`OrientableAtlasNear`). -/

/-!
# Index nonpositivity on the literal SW maps, modulo T3, compactness and orientability

This file substitutes the literal Seiberg–Witten data of a closed connected spin-c
4-manifold into `LiteralShapeNonpositivity.index_nonpos_of_literal_shapes`. The data are:
- the curvature calculus, Coulomb joint calculus, closed polarization, circle invariance
  and completed carriers, extracted exactly as in Codex's `SWReducibleExcisionGraph4`;
- Codex's literal common regular values (`SWCommonRegularValues4`), regular reducible
  (`SWRegularReducible4`) and irreducible manifolds (`SWIrreducibleManifold4`), applied to
  the same `T3`.

`positive_index_nonpos_of_hodge_inverse β u` proves the following. For every Coulomb inverse
`T3` (with its two inverse laws), suppose:
- every solution fibre of the literal SW equations is compact (S03);
- every witness atlas at every curvature value is orientable (S06).

Then the genuine reference complex Dirac index `k` satisfies `k ≤ 0`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualSWIndexNonpositivity4Near
open scoped ContDiff

private theorem originalTower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance
private theorem originalNormedTower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance

open Lean Meta Elab Term in
elab "storedLiteralNonpositivityNear% " ct:term " on " gt:term " symmetric " st:term " invariant " it:term
    " complete " pct:term "," ect:term "," fct:term " spinor " ut:term
    " complex " ent:term "," fnt:term " sard " sdt:term " reducible " rdt:term
    " manifolds " mnt:term : term => do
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
      let f2 := a2[9]!
      let sard ← elabTerm sdt none
      let red ← elabTerm rdt none
      let man ← elabTerm mnt none
      let baseArgs := #[P,E,F,Z,ng[2]!,ns[6]!,pc,ng[3]!,en,ns[7]!,etower,ec,
          ag[6]!,fn,ag[7]!,ftower,fc,a1[6]!,a1[7]!,G,f1,f2,D,L,B,c,u,hG,h1,hg,hs,hi]
      forallBoundedTelescope (← inferType sard) (some 3) fun xs _ => do
        unless xs.size == 3 do throwError "Expected actual T3 and its two inverse laws"
        let mut sel := mkAppN sard xs
        let mut t ← whnf (← inferType sel)
        for _ in [:4] do
          unless t.isAppOfArity ``And 2 do throwError "Expected common Sard conjunction"
          sel := mkAppN (mkConst ``And.right) #[t.getAppArgs[0]!,t.getAppArgs[1]!,sel]
          t ← whnf t.getAppArgs[1]!
        let hred := mkAppN red xs
        let k ← forallTelescopeReducing (← inferType hred) fun ys _ => do
          unless ys.size ≥ 3 do throwError "Expected regular reducible binders"
          let hkTy ← instantiateMVars (← inferType ys[2]!)
          unless hkTy.isAppOfArity ``LT.lt 4 do throwError "Expected positive reference index"
          pure hkTy.getAppArgs[3]!
        let mfull := mkAppN man xs
        let mty ← whnf (← inferType mfull)
        unless mty.isAppOfArity ``And 2 do throwError "Expected both actual manifold families"
        let hman1 := mkAppN (mkConst ``And.left) #[mty.getAppArgs[0]!,mty.getAppArgs[1]!,mfull]
        let part := mkAppN (mkConst ``LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes)
          (baseArgs ++ xs ++ #[k,sel,hred])
        let pty ← whnf (← inferType part)
        unless pty.isForall do throwError "Expected manifold premise"
        let hstx ← exprToSyntax hman1
        let hman ← elabTermEnsuringType (← `(fun η hη => ($hstx η hη).imp fun _ hw => hw.1))
          pty.bindingDomain!
        synthesizeSyntheticMVarsNoPostponing
        let hman ← instantiateMVars hman
        mkLambdaFVars xs (mkApp part hman)

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DeterminantCurvatureDescent4
open DeterminantCurvatureVariation4 SmoothDPlus4
open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

variable {κ : Type} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- **Index nonpositivity on the literal SW maps** (see the module docstring). -/
abbrev positive_index_nonpos_of_hodge_inverse [ConnectedSpace M]
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedLiteralNonpositivityNear%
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
    sard (SWCommonRegularValues4.positive_common_regular_parameters_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    reducible (SWRegularReducible4.positive_regular_reducible_kernel_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    manifolds (SWIrreducibleManifold4.positive_irreducible_manifolds_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
end IndexTheory.Index.ActualSWIndexNonpositivity4Near
#lint- only unusedArguments simpNF synTaut
