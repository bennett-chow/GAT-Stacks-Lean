import IndexTheory.Index.MetricCotangentH1Real
import IndexTheory.Index.HermitianSectionRellich
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RealCovectorH1Rellich
open Bundle Set DifferentialGeometry MetricComplexCotangent
  MetricCotangentH1Real MetricCotangentL2Real HermitianSectionH1
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedSpace ℝ (ComplexH1 Q σ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ _
/-- Compactness of the literal original real H1-to-L2 inclusion, obtained by
restricting the accepted actual Hermitian Rellich map to its closed real
subspaces. No new completion or norm equivalence is introduced. -/
theorem isCompactOperator_realInclusion :
    IsCompactOperator (MetricCotangentH1Real.realInclusion Q σ a b ha hb) := by
  have h : IsCompactOperator
      ((inclusion (F := C4) (V := Q.complexCore.Fiber) I g σ a b ha hb).restrictScalars ℝ) :=
    HermitianSectionRellich.isCompactOperator_inclusion (F := C4) (V := Q.complexCore.Fiber)
      I g σ a b ha hb
  unfold MetricCotangentH1Real.realInclusion
  apply (h.comp_clm (realH1Subspace Q σ a b ha hb).subtypeL).codRestrict
  exact isClosed_realSubspace Q
end IndexTheory.Index.RealCovectorH1Rellich
#print axioms IndexTheory.Index.RealCovectorH1Rellich.isCompactOperator_realInclusion
#lint- only unusedArguments simpNF synTaut
