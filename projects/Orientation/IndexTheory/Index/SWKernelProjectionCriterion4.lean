import IndexTheory.Index.SWUniformReducedH1Bound4
import IndexTheory.Index.KernelProjectionObstruction
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWKernelProjectionCriterion4
open Lean Meta Elab Term in
elab "actualKernelBoundCriterion% " ht:term " from " ct:term : term => do
  let h ← elabTerm ht none
  let c ← elabTerm ct none
  let rh ← whnf h
  let rc ← whnf c
  unless rh.isAppOfArity ``ReducedCoefficientBound.uniform_on_fiber 18 do
    throwError "Expected the proved actual original SW reduced coefficient bound"
  unless rc.isAppOfArity ``CoulombMaxPeetre.consequences 17 do
    throwError "Expected the proved actual original Coulomb consequences"
  let b := rh.getAppArgs
  let a := rc.getAppArgs
  let rb ← whnf b[16]!
  unless rb.isAppOfArity ``ReducedCoefficientBound.restrict_by_output_norm 13 do
    throwError "Expected the original K4 restriction of the proved complement bound"
  let d := rb.getAppArgs
  unless ← isDefEq a[0]! b[4]! do throwError "Original H1 carrier mismatch"
  let j ← withLocalDeclD `x b[0]! fun x =>
    mkLambdaFVars #[x] (mkApp d[7]! (mkApp b[11]! x))
  return mkAppN (mkConst ``KernelProjectionObstruction.uniform_norm_iff_kernel_projection
    [← getDecLevel b[0]!,← getDecLevel b[2]!,← getDecLevel b[3]!,
      ← getDecLevel a[0]!,← getDecLevel a[1]!,← getDecLevel a[2]!])
    #[b[0]!,b[2]!,b[3]!,a[0]!,a[1]!,a[2]!,b[6]!,a[4]!,a[5]!,a[6]!,
      a[7]!,a[8]!,a[9]!,a[10]!,a[13]!,b[9]!,b[10]!,j,h]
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

/-- On every literal original SW fiber, a uniform bound for the entire
coefficient in its original H1 norm is equivalent to a uniform bound for its
genuine original-H1 Coulomb kernel projection. The complement bound is proved
from the actual SW equations. No kernel vanishing or Hodge inverse is assumed. -/
abbrev actual_original_H1_bound_iff_kernel_projection_bound
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  actualKernelBoundCriterion%
    (SWUniformReducedH1Bound4.actual_uniform_original_kernel_reduced_H1_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    from (ActualCoulombH1Kernel4.actual_Coulomb_H1_consequences
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀)
end IndexTheory.Index.SWKernelProjectionCriterion4
#print axioms IndexTheory.Index.SWKernelProjectionCriterion4.actual_original_H1_bound_iff_kernel_projection_bound
#lint- only unusedArguments simpNF synTaut
