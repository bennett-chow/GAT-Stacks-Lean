import IndexTheory.Index.InvariantQuotientEmbedding
import IndexTheory.Index.SWBoundedSolutionCompactness4
import IndexTheory.Index.SWParameterQuotient4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWCompactCircleQuotient4
open Set Topology
open Lean Meta Elab Term in
elab "storedCompactSolutionQuotient% " kind:ident " from " kt:term " on " gt:term
    " circle " act:term " curvature " qt:term " complex " ft:term " spinor " ut:term : term => do
  let k ← elabTerm kt none
  let g ← elabTerm gt none
  let action ← elabTerm act none
  let q ← elabTerm qt none
  let fn ← elabTerm ft none
  let u ← elabTerm ut none
  let cg ← instantiateMVars (← inferType g)
  unless cg.isAppOfArity ``ContDiff 10 do throwError "Expected original actual shifted calculus"
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let P := prod[0]!
  let E := prod[1]!
  let F := ag[5]!
  let G := ag[9]!
  let mut proof := action
  let mut ty ← whnf (← inferType action)
  let mut pieces : Array Expr := #[]
  for _ in [:7] do
    unless ty.isAppOfArity ``And 2 do throwError "Expected all genuine physical Circle action laws"
    let aa := ty.getAppArgs
    pieces := pieces.push (mkAppN (mkConst ``And.left) #[aa[0]!,aa[1]!,proof])
    proof := mkAppN (mkConst ``And.right) #[aa[0]!,aa[1]!,proof]
    ty ← whnf aa[1]!
  let A ← forallTelescopeReducing (← inferType pieces[1]!) fun xs eq => do
    unless xs.size==1 && eq.isAppOfArity ``Eq 3 do throwError "Expected genuine identity law"
    pure eq.getAppArgs[1]!.appFn!.appFn!
  let qty ← whnf (← inferType q)
  unless qty.isAppOfArity ``And 2 do throwError "Expected actual signed curvature invariance"
  let hf := mkAppN (mkConst ``And.left) #[qty.getAppArgs[0]!,qty.getAppArgs[1]!,q]
  let f1 ← forallTelescopeReducing (← inferType hf) fun xs eq => do
    unless xs.size==2 && eq.isAppOfArity ``Eq 3 do throwError "Expected actual invariant curvature map"
    pure eq.getAppArgs[2]!.appFn!
  let fty ← whnf (← inferType f1)
  let Z := fty.bindingBody!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let uz ← getDecLevel Z
  forallTelescopeReducing (← inferType k) fun xs body => do
    unless xs.size == 3 && body.isAppOfArity ``And 2 do
      throwError "Expected actual T3 left inverse, parameter, sequence and compactness conclusions"
    let kc := mkAppN (mkConst ``And.right) #[body.getAppArgs[0]!,body.getAppArgs[1]!,mkAppN k xs]
    let result ← forallBoundedTelescope (← inferType kc) (some 5) fun ys conclusion => do
      unless conclusion.isAppOfArity ``IsCompact 3 do throwError "Expected compactness of literal actual solution set"
      let args := #[P,E,F,Z,ng[2]!,ng[3]!,ag[6]!,fn,G,f1,u,A,
        pieces[1]!,pieces[2]!,pieces[3]!,pieces[4]!,hf,pieces[5]!]
      let value ← if kind.getId == `topology then
          pure <| mkAppN (mkConst ``CompactCircleSolutionQuotient.solution_quotients [up,ue,uf,uz])
            (args ++ #[proof,xs[2]!,mkAppN kc ys])
        else if kind.getId == `embedding then
          pure <| mkAppN (mkConst ``InvariantQuotientEmbedding.solution_quotient_embeddings [up,ue,uf,uz])
            (args ++ #[xs[2]!,mkAppN kc ys])
        else throwError "Expected topology or embedding of the actual quotient"
      mkLambdaFVars ys value
    mkLambdaFVars xs result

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

/-- The actual full SW solution fiber, including its reducible point, has its
compact Hausdorff Circle orbit quotient under the explicit actual T3 left inverse
and uniform original coefficient-H4 / physical-spinor-L2 bounds. Every positive
physical-radius truncation has the actual compact Hausdorff free orbit quotient.
No extra action/invariance, quotient topology or compactness premise remains. -/
abbrev positive_compact_solution_quotients_of_hodge_left_inverse_and_bounds
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedCompactSolutionQuotient% topology from
    (SWBoundedSolutionCompactness4.positive_solution_compactness_of_hodge_left_inverse_and_bounds
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    circle (UniversalCircle4.positive_shifted_circle
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)
    curvature (SWParameterQuotient4.positive_parameter_quotient
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    complex (HermitianSectionH3.h3InnerProductSpace
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
    spinor u
/-- Actual physical-radius truncation quotients embed as closed subsets of the
full actual SW solution quotient, with the exact formula on representatives
and exact entire image. Actual T3 and uniform norm bounds remain explicit. -/
abbrev positive_truncated_quotient_embeddings_of_hodge_left_inverse_and_bounds
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedCompactSolutionQuotient% embedding from
    (SWBoundedSolutionCompactness4.positive_solution_compactness_of_hodge_left_inverse_and_bounds
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    circle (UniversalCircle4.positive_shifted_circle
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)
    curvature (SWParameterQuotient4.positive_parameter_quotient
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    complex (HermitianSectionH3.h3InnerProductSpace
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
    spinor u
end IndexTheory.Index.SWCompactCircleQuotient4
#lint- only unusedArguments simpNF synTaut
