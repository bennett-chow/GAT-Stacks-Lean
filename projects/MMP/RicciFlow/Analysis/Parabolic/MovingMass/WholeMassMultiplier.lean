/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.DifferentiabilityStatement
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.PhysicalPairing
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactMetricProducer
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactDensityProducer
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.LocalizedH10
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactTimeRemainder
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CoefficientConnection
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompletionLaws
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.GeometricTimeDerivatives

/-! SOURCE only: complete statements and unelaborated proof candidates. -/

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
/-- Entire original family plus geometric coefficient/core/local multiplier suppliers.
All operator and comparison estimates are outputs. Trace and raw-data density are
separate producers, not assumed solved here. -/
def WholeFamily [I.Boundaryless] : Prop :=
  OriginalFamily (I := I) (M := M) (D := D) ∧
  FiberContract (I := I) (M := M) ∧ SmoothActionContract (I := I) (M := M) ∧
  DerivativeFamily (I := I) (M := M) (D := D) ∧
  ReversedDerivativeFamily (I := I) (M := M) (D := D) ∧
  CompactCoefficientContract (I := I) (M := M) (D := D) ∧
  CovectorCoreContract (I := I) (M := M) ∧ L2MultiplierContract (I := I) (M := M) ∧
  H10MultiplierContract (I := I) (M := M) ∧
  MovingMultiplierContract (I := I) (M := M) (D := D)
/-- No section binder may disappear from the full original geometric telescope. -/
def FullGeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (D : RealTimeInterval),
      WholeFamily (I := I) (M := M) (D := D)

end Pro.MovingMass
