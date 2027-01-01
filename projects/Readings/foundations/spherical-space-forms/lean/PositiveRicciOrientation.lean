/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Hamilton
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback

/-! # An orientation on a positive-Ricci three-manifold

The action on the covering three-sphere preserves its outward orientation.
The quotient therefore has a smooth orientation, which we pull back to the
original manifold through its spherical space form presentation.
-/

noncomputable section

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A spherical three-space form inherits a smooth orientation through the
diffeomorphism with the orbit space of its finite free orthogonal action. -/
theorem nonempty_smoothOrientation_of_isSphericalSpaceForm
    (h : isSphericalSpaceForm (I := I) (M := M)) : Nonempty (SmoothOrientation I M) := by
  obtain ⟨S⟩ := h
  let G := sphericalSpaceFormGroupOfRoundSphereQuotient S.quotient
  let f : M ≃ₘ⟮I, 𝓡 3⟯ G.Orbit :=
    S.equiv.trans (sphericalSpaceFormOrbitDiffeomorph S.quotient).symm
  have o : ManifoldOrientation (𝓡 3) G.Orbit (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
    simpa only [finrank_euclideanSpace_fin] using G.smoothQuotient.orientation
  exact ⟨pullbackSmoothOrientation I (𝓡 3) f f.contMDiff
    (fun x => (f.mfderivToContinuousLinearEquiv (by simp) x).bijective)
    (smoothOrientationOfManifoldOrientation (𝓡 3) o)⟩

/-- The hypotheses of Hamilton's theorem themselves supply an orientation on
the given smooth manifold. -/
theorem nonempty_manifoldOrientation_of_admitsPositiveRicci
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    (hM : Topology.ThreeManifold.isClosedThreeManifold (I := I) (M := M))
    (hpos : Curvature.admitsPositiveRicci (I := I) (M := M)) :
    Nonempty (ManifoldOrientation I M 3) := by
  obtain ⟨o⟩ := nonempty_smoothOrientation_of_isSphericalSpaceForm
    (PDE.RicciFlow.HamiltonPositiveRicci.hamilton_positive_ricci hM hpos).2
  obtain ⟨O, _⟩ := exists_manifoldOrientation_eq_of_smoothOrientation I o
  exact hM.2.2.2 ▸ ⟨O⟩

end DifferentialGeometry.Geometry
