/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.Manifold.Boundary.ProjectiveObstruction
import DifferentialGeometry.Topology.Morse.SublevelEuclidean

/-! The unoriented obstruction at the end of the proof of Theorem 5.12. -/

noncomputable section

open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry

open Topology.Morse

/-- A regular level bounding a compact sublevel in a smooth three-manifold
cannot be homeomorphic to the real projective plane. The ambient manifold
and its sublevel may both be nonorientable. -/
theorem not_homeomorphic_projectivePlane_of_compact_regular_sublevel
    {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel 3) H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (h : M → ℝ) (a : ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hreg : ∀ x : M, h x = a → mfderiv I 𝓘(ℝ) h x ≠ 0)
    (hcpt : IsCompact {x : M | h x ≤ a}) :
    ¬ Nonempty ({x : M // h x = a} ≃ₜ Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) := by
  let := manifoldSublevelEuclideanChartedSpace I h a hh hreg
  let := manifoldSublevelEuclidean_isManifold I h a hh hreg
  let : CompactSpace (SublevelSpace h a) := isCompact_iff_compactSpace.mp hcpt
  rintro ⟨e⟩
  apply DifferentialGeometry.Manifold.not_boundary_homeomorphic_projectivePlane
    (M := SublevelSpace h a)
  exact ⟨(manifoldSublevelEuclideanBoundaryHomeomorph I h a hh hreg).trans e⟩

end DifferentialGeometry
