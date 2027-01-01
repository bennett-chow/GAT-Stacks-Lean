/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.ConsumerStatement
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.DenseCoreExtension
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.MassProductRule

/-! Unelaborated SOURCE candidates; no kernel-check claim. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- Each frozen original body is retained; this identity is between actual functions. -/
theorem original_covector_identity :
    @CovectorMassContract = @Pro.MovingHodge.CovectorMassContract := rfl
/-- Same original reversed-vector body and all smooth support assumptions. -/
theorem original_vector_identity :
    @VectorMassContract = @Pro.MovingHodge.VectorMassContract := rfl
/-- Compactness stays on K, not silently promoted to ambient CompactSpace. -/
theorem original_compact_identity :
    @CompactMetricContract = @Pro.MovingHodge.CompactMetricContract := rfl
/-- Literal original multiplier body, including every bound and physical pairing. -/
theorem original_multiplier_identity :
    @CovectorMassMultiplierContract = @Pro.MovingHodge.CovectorMassMultiplierContract := rfl
/-- Transparent native family is the entire expanded proposed family. -/
theorem native_identity [I.Boundaryless] :
    NativeFamily (I := I) (M := M) (D := D) = WholeFamily (I := I) (M := M) (D := D) := rfl
/-- Original family follows from the proposed whole conclusion without a new hypothesis. -/
theorem original_of_whole [I.Boundaryless]
    (h : WholeFamily (I := I) (M := M) (D := D)) :
    OriginalFamily (I := I) (M := M) (D := D) := h.1
/-- Consumers are part of the whole promised output, not a detached optional checklist. -/
theorem full_identity : Models.Full.{uE,uH,uM} =
    (FullGeometricFamily.{uE,uH,uM} ∧ Models.ConsumerFamily) := rfl

end Pro.MovingMass
