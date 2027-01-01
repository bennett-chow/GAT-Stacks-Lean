/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.VectorBundleMicrobundle
public import Smoothability.Topology.MicrobundleNeighborhoodTransport

/-! # Original tangent and diagonal microbundles on a smooth manifold

The original tangent vector bundle supplies its microbundle. The already
constructed `tangentDiagonalNeighborhoodEquiv` then transfers that property
to the original diagonal and first projection. Its actual neighborhood maps
remain available through the imported concrete equivalence.

The boundaryless model with corners may have an arbitrary model space `H`.
No additional charted-space structure on the normed model is introduced.
-/

public section
noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace Smoothability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ F] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The original tangent zero section and projection form a microbundle, using
the actual tangent bundle's linear trivializations and original topology. -/
theorem isTopologicalMicrobundle_tangent :
    IsTopologicalMicrobundle F (tangentZeroSectionMap I M) (tangentProjectionMap I M) :=
  isTopologicalMicrobundle_vectorBundle F (TangentSpace I : M → Type _)

include I in
/-- The original diagonal of a compact Hausdorff smooth boundaryless manifold
is a microbundle with its original first projection. The proof transfers the
actual tangent microbundle through the actual diagonal-neighborhood equivalence.
No metric, orientation, simply-connectedness or nonempty-space premise is needed. -/
theorem isTopologicalMicrobundle_smooth_diagonal :
    IsTopologicalMicrobundle F (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)) :=
  (isTopologicalMicrobundle_tangent I M).transport (tangentDiagonalNeighborhoodEquiv I M)

end Smoothability
