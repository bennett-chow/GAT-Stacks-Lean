import IndexTheory.Index.SWUniformReducedH1Bound4
import IndexTheory.Index.CompactReducedFiber
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWReducedL2Compactness4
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

/-- On each literal original SW fiber, the actual real H1 coefficient after
removing precisely its genuine Coulomb kernel projection has relatively compact
image in the SAME original real L2 carrier. This uses the proved original Rellich
map and the actual uniform curvature/spinor estimates, with no coefficient norm
premise, T3, Hodge theorem, or alteration of the fiber. -/
abbrev actual_original_reduced_L2_precompact
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  CompactReducedFiber.isCompact_closure_on_fiber _ _ _
    (MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀)
    (RealCovectorH1Rellich.isCompactOperator_realInclusion Q σ a₀ b₀ ha₀ hb₀)
    (SWUniformReducedH1Bound4.actual_uniform_original_kernel_reduced_H1_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
end IndexTheory.Index.SWReducedL2Compactness4
#print axioms IndexTheory.Index.SWReducedL2Compactness4.actual_original_reduced_L2_precompact
#lint- only unusedArguments simpNF synTaut
