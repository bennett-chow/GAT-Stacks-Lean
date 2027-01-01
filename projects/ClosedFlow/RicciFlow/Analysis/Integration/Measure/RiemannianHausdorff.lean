/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Completeness
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Normalized Hausdorff measure of the actual Riemannian distance

Use Mathlib's Euclidean-normalized Hausdorff measure on the canonical metric
induced by the actual Riemannian metric. In codimension one this defines boundary
area without choosing a boundary chart or orientation. The identification with
the pinned smooth hypersurface integration measure is a separate theorem.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The Euclidean-normalized d-dimensional Hausdorff measure for the actual
Riemannian distance, retaining the original manifold topology and Borel sets. -/
def riemannianHausdorffMeasure (g : SmoothRiemannianMetric I M) (d : ℕ) : Measure M :=
  letI : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : T3Space M := inferInstance
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  Measure.euclideanHausdorffMeasure d

/-- Boundary area is the normalized codimension-one measure of the actual frontier. -/
def boundaryArea (g : SmoothRiemannianMetric I M) (Ω : Set M) : ℝ≥0∞ :=
  riemannianHausdorffMeasure g (Module.finrank ℝ E - 1) (frontier Ω)

end RicciFlow.Analysis.Integration.Measure
