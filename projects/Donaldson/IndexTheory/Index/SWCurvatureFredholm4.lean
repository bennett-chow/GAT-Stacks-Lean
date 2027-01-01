import IndexTheory.Index.CurvatureProjectionFredholm
import IndexTheory.Index.SWCurvatureCalculus4
import IndexTheory.Index.UniversalFirstParameter4
import IndexTheory.Index.CoulombBanach4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWCurvatureFredholm4
open scoped ContDiff
private theorem actual_index_package {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace (P × E)] [CompleteSpace Z]
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (f1 f2 : P × E → Z) (L : P →L[ℝ] Z)
    (hfirst : ∀ x : P × E, u+x.2≠0 → G x=0 →
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).toLinearMap.index =
        2*(D x.1).toLinearMap.index ∧
      (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x) →
        Function.Surjective (D x.1)))
    (hsecond : ∀ x, HasFDerivAt f2 (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x)) :
    ∀ T3 : Z →L[ℝ] P,
      L.comp T3=ContinuousLinearMap.id ℝ Z →
      T3.comp L=ContinuousLinearMap.id ℝ P →
      ∀ x : P × E, u+x.2≠0 → G x=0 →
        (LevelSetFredholmCriticalValues.restrictedDerivative G f1 x).IsFredholm ∧
        (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).IsFredholm ∧
        (LevelSetFredholmCriticalValues.restrictedDerivative G f1 x).toLinearMap.index =
          2*(D x.1).toLinearMap.index ∧
        (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).toLinearMap.index =
          2*(D x.1).toLinearMap.index ∧
        (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x) ↔
          Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x)) ∧
        (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x) →
          Function.Surjective (D x.1)) := by
  intro T3 hr hl x hn hz
  have hf := hfirst x hn hz
  obtain ⟨h1,h2,i1,i2,hs⟩ := CurvatureProjectionFredholm.two_curvature_derivatives
    G f1 f2 L T3 hr hl x hf.1 (hsecond x) (hcompact x)
  exact ⟨h1,h2,i1.trans hf.2.1,i2.trans hf.2.1,hs,fun h => hf.2.2 (hs.mp h)⟩

open Lean Meta Elab Term in
elab "storedSWIndices% " ct:term " on " gt:term " first " ft:term
    " complete " xt:term "," zt:term " spinor " ut:term
    " complex " ent:term "," fnt:term : term => do
  let h ← elabTerm ct none
  let hg ← elabTerm gt none
  let hf ← elabTerm ft none
  let hx ← elabTerm xt none
  let hz ← elabTerm zt none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let ty ← whnf (← inferType h)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual curvature calculus"
  let c1 := ty.getAppArgs[0]!
  let c2 := ty.getAppArgs[1]!.getAppArgs[0]!
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && c2.isAppOfArity ``ContDiff 10 &&
      cg.isAppOfArity ``ContDiff 10 do throwError "Expected actual smooth maps"
  let a1 := c1.getAppArgs
  let a2 := c2.getAppArgs
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let ns := ag[4]!.getAppArgs
  let f2args := a2[9]!.getAppArgs
  unless f2args.size > 1 do throwError "Expected actual affine curvature-only map"
  let L := f2args[f2args.size-2]!
  let mut hc := h
  let mut t := ty
  for _ in [:3] do
    unless t.isAppOfArity ``And 2 do throwError "Expected actual derivative package"
    hc := mkAppN (mkConst ``And.right) #[t.getAppArgs[0]!,t.getAppArgs[1]!,hc]
    t ← whnf t.getAppArgs[1]!
  unless t.isAppOfArity ``And 2 do throwError "Expected actual second derivative and compactness"
  let hsecond := mkAppN (mkConst ``And.left) #[t.getAppArgs[0]!,t.getAppArgs[1]!,hc]
  let hcompact := mkAppN (mkConst ``And.right) #[t.getAppArgs[0]!,t.getAppArgs[1]!,hc]
  let P := prod[0]!
  let E := prod[1]!
  let F := ag[5]!
  let Z := a1[5]!
  let G := ag[9]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let uz ← getDecLevel Z
  withLocalDeclD `p P fun p => do
    withLocalDeclD `v E fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,p,v]
      let mut value := (mkApp G pair).headBeta
      while value.isApp && value.getAppFn.isLambda do value := value.headBeta
      let d := value.appFn!.getAppArgs.back!
      let dty ← inferType d
      unless dty.isAppOfArity ``ContinuousLinearMap 13 do
        throwError "Expected SAME named complex Dirac, found {dty}"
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
      return mkAppN (mkConst ``actual_index_package [up,ue,uf,uz])
        #[P,E,F,Z,ng[2]!,ns[6]!,ng[3]!,en,ns[7]!,ag[6]!,fn,ag[7]!,a1[6]!,a1[7]!,
          hx,hz,G,D,u,a1[9]!,a2[9]!,L,hf,hsecond,hcompact]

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

/-- Completeness of the literal closed original-H3 self-dual target. -/
abbrev targetComplete :=
  storedClosedComplete%
    (HermitianSectionH3.h3Complete (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb)
    using (HermitianSectionH3ClosedRange.isClosed_allChartRange
      (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
      imaginarySelfDual isClosed_imaginarySelfDual)

/-- Both genuine curvature parameter derivatives have real index twice the SAME
complex Dirac index, conditional ONLY on the displayed actual two-sided T3.
All derivative, compactness, completeness and first-projection premises are
supplied by their genuine original-carrier producers. -/
abbrev positive_parameter_indices_of_hodge_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) [ConnectedSpace M] :=
  storedSWIndices%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    first (UniversalFirstParameter4.positive_first_projection_at_all_points
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)
    complete (CoulombBanach4.K4PositiveH4ProductCompleteSpace
      Q σ a₀ b₀ ha₀ hb₀ C ρ a b ha hb), (targetComplete C g ρ a b ha hb)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace,
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
end IndexTheory.Index.SWCurvatureFredholm4
#lint- only unusedArguments simpNF synTaut
