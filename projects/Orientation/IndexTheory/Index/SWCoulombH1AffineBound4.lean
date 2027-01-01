import IndexTheory.Index.CoulombK4H1LowerBound4
import IndexTheory.Index.FiberFirstOrderBound
import IndexTheory.Index.SWUniformCurvatureBound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWCoulombH1AffineBound4
open Lean Meta Elab Term in
elab "joinOriginalFiberFirstOrder% " ht:term " output " ot:term : term => do
  let h ← elabTerm ht none
  let ho ← elabTerm ot none
  let ht ← whnf h
  let ot ← whnf ho
  unless ht.isAppOfArity ``FirstOrderKernelBound.restrict_to_zero 17 do
    throwError "Expected the proved actual K4 lower estimate"
  unless ot.getAppArgs.size==12 do
    throwError "Expected the proved literal simultaneous curvature bound"
  let a := ht.getAppArgs
  let b := ot.getAppArgs
  let P := a[0]!
  let X := b[0]!
  let xt ← whnf X
  unless xt.isAppOfArity ``Prod 2 do throwError "Expected the original coefficient-spinor product carrier"
  unless ← isDefEq xt.getAppArgs[0]! P do throwError "Original Coulomb carrier mismatch"
  let π := mkAppN (mkConst ``Prod.fst [← getDecLevel P,← getDecLevel xt.getAppArgs[1]!])
    #[P,xt.getAppArgs[1]!]
  let composeJ := fun (map : Expr) => withLocalDeclD `κ P fun κ =>
    mkLambdaFVars #[κ] (mkApp map (mkApp a[15]! κ))
  let r ← composeJ a[10]!
  let d ← composeJ a[12]!
  let i ← composeJ a[13]!
  return mkAppN (mkConst ``FiberFirstOrderBound.affine_on_fiber
    [← getDecLevel X,← getDecLevel P,← getDecLevel b[1]!,← getDecLevel b[2]!,
      ← getDecLevel a[2]!,← getDecLevel a[4]!,← getDecLevel a[5]!])
    #[X,P,b[1]!,b[2]!,a[2]!,a[4]!,a[5]!,b[4]!,a[6]!,a[8]!,a[9]!,
      b[6]!,b[7]!,π,r,d,i,b[8]!,b[9]!,h,ho]

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4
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
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- The actual original SW fiber has a uniform affine H1 coefficient
estimate, with its original coefficient L2 remainder displayed. This is not
a uniform H1 bound and assumes no coefficient norm bound or Hodge inverse. -/
abbrev actual_original_fiber_H1_affine_bound
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  joinOriginalFiberFirstOrder%
    (CoulombK4H1LowerBound4.actual_K4_H1_lower_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    output (SWUniformCurvatureBound4.positive_uniform_quadratic_curvature_dPlus_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
end IndexTheory.Index.SWCoulombH1AffineBound4
#print axioms IndexTheory.Index.SWCoulombH1AffineBound4.actual_original_fiber_H1_affine_bound
#lint- only unusedArguments simpNF synTaut
