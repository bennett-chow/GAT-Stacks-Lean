import IndexTheory.Index.OriginalK4ReducedBound4
import IndexTheory.Index.SWUniformCurvatureBound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWUniformReducedH1Bound4
open Lean Meta Elab Term in
elab "joinOriginalReducedFiber% " ht:term " output " ot:term : term => do
  let h ← elabTerm ht none
  let ho ← elabTerm ot none
  let ht ← whnf h
  let ot ← whnf ho
  unless ht.isAppOfArity ``ReducedCoefficientBound.restrict_by_output_norm 13 do
    throwError "Expected the proved original K4 kernel-reduced bound"
  unless ot.getAppArgs.size==12 do throwError "Expected the proved literal simultaneous curvature bound"
  let a := ht.getAppArgs
  let b := ot.getAppArgs
  let P := a[0]!
  let X := b[0]!
  let xt ← whnf X
  unless xt.isAppOfArity ``Prod 2 do throwError "Expected the original coefficient-spinor product"
  unless ← isDefEq xt.getAppArgs[0]! P do throwError "Original Coulomb carrier mismatch"
  let π := mkAppN (mkConst ``Prod.fst [← getDecLevel P,← getDecLevel xt.getAppArgs[1]!])
    #[P,xt.getAppArgs[1]!]
  let r ← withLocalDeclD `κ P fun κ => mkLambdaFVars #[κ] (mkApp a[8]! (mkApp a[7]! κ))
  return mkAppN (mkConst ``ReducedCoefficientBound.uniform_on_fiber
    [← getDecLevel X,← getDecLevel P,← getDecLevel b[1]!,← getDecLevel b[2]!,
      ← getDecLevel a[1]!,← getDecLevel a[3]!])
    #[X,P,b[1]!,b[2]!,a[1]!,a[3]!,b[4]!,a[4]!,a[6]!,b[6]!,b[7]!,π,r,a[10]!,b[8]!,b[9]!,h,ho]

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

/-- On every literal original SW fiber, the real coefficient after removal
of its actual finite-dimensional H1 Coulomb kernel component has a uniform
bound in the SAME original H1 norm. No coefficient norm premise, kernel
vanishing, H4 regularity gain, or Hodge inverse is assumed. The removed
kernel component remains an explicit separate obstruction. -/
abbrev actual_uniform_original_kernel_reduced_H1_bound
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  joinOriginalReducedFiber%
    (OriginalK4ReducedBound4.actual_original_K4_reduced_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    output (SWUniformCurvatureBound4.positive_uniform_quadratic_curvature_dPlus_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
end IndexTheory.Index.SWUniformReducedH1Bound4
#print axioms IndexTheory.Index.SWUniformReducedH1Bound4.actual_uniform_original_kernel_reduced_H1_bound
#lint- only unusedArguments simpNF synTaut
