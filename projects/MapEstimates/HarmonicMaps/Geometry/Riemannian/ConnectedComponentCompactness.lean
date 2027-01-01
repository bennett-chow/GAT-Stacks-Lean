/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
Copyright (c) 2026 The DifferentialGeometry contributors.
The reservation above applies only to original additions. No upstream source
is relicensed; adapted material remains under Apache License 2.0.
The connected-component compactness proof below adapts DifferentialGeometry,
Geometry/Metric/Completeness/ConnectedComponent.lean, revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342, under its Apache-2.0 license.
See LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt for the retained license and notice.
The adaptation permits an arbitrary boundaryless model with corners and
derives the regularity axiom from local compactness and Hausdorffness.
No global sigma-compactness conclusion is claimed.
-/
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Topology.Compactness.Connected
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Sigma compactness of one Riemannian connected component

The actual open component is sigma compact in its original topology. Arbitrary
finite-dimensional boundaryless models are allowed. No ambient sigma compactness,
connectedness, completeness or positive-dimensional assumption is introduced.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Each connected component is sigma compact in its original topology. -/
theorem sigmaCompactSpace_connectedComponent_of_smoothRiemannianMetric
    (g : SmoothRiemannianMetric I M) (p : M) :
    SigmaCompactSpace (connectedComponentOpen (I := I) p) := by
  let C := connectedComponentOpen (I := I) p
  let gC : SmoothRiemannianMetric I C := g.restrictOpen C
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I) p
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace H C
  let : IsManifold I 1 C := IsManifold.of_le (I := I) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace I : C → Type _) := ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace C := EMetricSpace.ofRiemannianMetric I C
  exact DifferentialGeometry.Topology.sigmaCompactSpace_of_preconnected C

end DifferentialGeometry.Geometry
end
