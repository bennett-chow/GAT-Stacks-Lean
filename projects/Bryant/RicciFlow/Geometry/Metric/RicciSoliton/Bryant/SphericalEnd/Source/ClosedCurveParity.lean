/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Homology.BoundaryEulerIndexOne
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import DifferentialGeometry.Topology.Morse.SublevelEuclidean

/-! # Parity of scalar crossings on a compact smooth one-manifold

The regular sublevel is a compact one-manifold with boundary. Its boundary is
the given level. The Euler characteristic formula for the boundary supplies
even parity without any choice of orientation on the ambient physical slice.
-/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Homology DifferentialGeometry.Topology.Morse
namespace BryantBlueprint.SphericalEnd

/-- A compact smooth one-manifold has an even number of boundary points. -/
theorem even_natCard_boundary_one_manifold {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) ∞ M]
    [T2Space M] [CompactSpace M] : Even (Nat.card ((𝓡∂ 1).boundary M)) := by
  let I := 𝓡∂ 1
  let B := BoundaryManifold I M
  let J := HasSmoothBoundary.boundaryModel I
  let : CompactSpace B := isCompact_iff_compactSpace.mp
    ((I.isClosed_boundary (n := ∞) (by simp)).isCompact)
  let : Subsingleton (HasSmoothBoundary.boundaryE I) := by
    change Subsingleton (EuclideanSpace ℝ (Fin 0))
    infer_instance
  let : DiscreteTopology B := discrete_topology_of_subsingleton_model J
  let : Finite B := finite_of_compact_subsingleton_model J
  have h := eulerChar_intrinsicBoundary_eq_of_dimension_one (M := M) ℚ
  change eulerChar ℚ (TopCat.of B) = _ at h
  rw [eulerChar_of_finite_totallyDisconnected] at h
  change Even (Nat.card B)
  have h₁ : Even (Nat.card B : ℤ) := by
    refine ⟨eulerChar ℚ (TopCat.of M), ?_⟩
    simpa only [pow_one, sub_neg_eq_add, one_add_one_eq_two, two_mul] using h
  exact_mod_cast h₁

/-- Each regular scalar value on a closed one-manifold has even preimage
cardinality, also when the level is empty or the manifold is disconnected. -/
theorem even_natCard_regular_curve_level {H M : Type} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel 1) H)
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x) :
    Even (Nat.card (LevelSetSpace f a)) := by
  let : CompactSpace (SublevelSpace f a) :=
    isCompact_iff_compactSpace.mp ((isClosed_le hf.continuous continuous_const).isCompact)
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  have h := even_natCard_boundary_one_manifold (M := SublevelSpace f a)
  exact (Nat.card_congr (manifoldSublevelEuclideanBoundaryHomeomorph I f a hf hreg).toEquiv) ▸ h

end BryantBlueprint.SphericalEnd
