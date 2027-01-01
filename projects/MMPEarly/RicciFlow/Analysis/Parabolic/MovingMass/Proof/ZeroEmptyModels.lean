/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.WholeGeometric
import RicciFlow.Analysis.Parabolic.MovingMass.ConsumerStatement

/-! Genuine zero-dimensional and empty native-domain consumers. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance nativeDomainComplete (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    CompleteSpace (nativeDomainL2 h Ω 0 1) := by
  rw [nativeDomainL2_eq_closedCoreRange]
  infer_instance


omit [SigmaCompactSpace M] in
/-- A core supported in the empty domain is the actual zero core element. -/
theorem nativeInteriorCore_empty (h : SmoothRiemannianMetric I M)
    (u : interiorCore h (∅ : Set M) 0 1) : u = 0 := by
  apply Subtype.ext
  apply nativeCoreCovector_injective h
  funext x
  have hz : u.val.toSection x = 0 := by
    by_contra hn
    exact Set.notMem_empty x (u.property (subset_closure hn))
  change nativeCovector x (u.val.toSection x) = nativeCovector x 0
  rw [hz]

/-- Density in the original closed domain gives its actual zero space when the domain is empty. -/
theorem nativeDomainL2_empty (h : SmoothRiemannianMetric I M)
    (f : nativeDomainL2 h (∅ : Set M) 0 1) : f = 0 := by
  refine (nativeInteriorL2Map_dense h ∅).induction_on f
    (isClosed_eq continuous_id continuous_const) ?_
  intro u
  rw [nativeInteriorCore_empty h u, map_zero]

namespace Models
/-- Fin 0 supplies both zero cotangent fibers and the complete quantified geometric theorem. -/
theorem zeroDimensionalConsumer : ZeroDimensionalConsumer := by
  constructor
  · intro u
    funext x
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = 0 := by
      exact @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance v 0
    simp only [hv, map_zero]
  · intro D
    exact wholeFamily

/-- Empty-domain equivalences are produced on the original zero subspace. -/
theorem emptyDomainConsumer : EmptyDomainConsumer := by
  intro h g
  exact ⟨nativeDomainL2_empty h,
    l2Multiplier h g ∅ isOpen_empty (by simp)⟩

/-- The original arbitrary Empty atlas is retained in the full geometric theorem. -/
theorem emptyCarrierConsumer : EmptyCarrierConsumer := by
  intro hC hM D
  exact wholeFamily
end Models

end Pro.MovingMass
