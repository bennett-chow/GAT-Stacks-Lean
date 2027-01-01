/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Time slices of a smooth Riemannian flow as metric-flow slices

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7,
display (3.11) (arXiv 2008.09298v2, display `eq_met_flow_from_SRF`): the time-`t` slice of the
metric flow attached to a smooth flow `(g_t)` on `M` is `X_t := M × {t}` with `d_t := d_{g_t}`,
"the length metric induced by `g_t`".

`RiemannianSlice g` is a type synonym of `M` carrying the Riemannian length distance
`riemannianEDistOf g` of the pinned DifferentialGeometry library (the infimum of lengths of `C¹`
paths, Mathlib's `Manifold.riemannianEDist`). Each time of a flow gives its own synonym, so the
distances of different times never collide as instances.

On a connected Hausdorff manifold the distance is finite and defines a metric whose topology is
*definitionally* the manifold topology. The measurable structure is the Borel structure of `M`.
For a compact connected manifold the slice is therefore a complete separable Borel metric
space: Definition 3.1(3) for the smooth flow.
-/

open Set Function Bundle Manifold TopologicalSpace MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace Bamler.SmoothFlow

open DifferentialGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The manifold `M` regarded as the slice carrying the length distance of the metric `g`. -/
@[nolint unusedArguments]
def RiemannianSlice (_g : SmoothRiemannianMetric I M) : Type u := M

namespace RiemannianSlice

variable (g : SmoothRiemannianMetric I M)

/-- The identification of the manifold with its slice. -/
def ofManifold : M ≃ RiemannianSlice g := Equiv.refl M

/-- The slice carries the manifold topology. -/
instance instTopologicalSpace : TopologicalSpace (RiemannianSlice g) :=
  ‹TopologicalSpace M›

/-- The slice carries the Borel structure of the manifold. -/
instance instMeasurableSpace : MeasurableSpace (RiemannianSlice g) := borel M

/-- The measurable structure is the Borel structure of the slice topology. -/
instance instBorelSpace : BorelSpace (RiemannianSlice g) := ⟨rfl⟩

/-- Compactness of the manifold passes to the slice. -/
instance instCompactSpace [CompactSpace M] : CompactSpace (RiemannianSlice g) :=
  ‹CompactSpace M›

/-- The identification of the manifold with its slice is a homeomorphism. -/
def homeomorph : M ≃ₜ RiemannianSlice g where
  toEquiv := ofManifold g
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

variable [T2Space M] [RegularSpace M] [PreconnectedSpace M]

/-- The Riemannian length distance as a metric on the slice. Its topology is definitionally the
manifold topology, so it agrees with `instTopologicalSpace`. -/
instance instMetricSpace : MetricSpace (RiemannianSlice g) :=
  letI : PseudoMetricSpace M := g.toPseudoMetricSpace
  haveI : T0Space M := (inferInstance : T2Space M).t1Space.t0Space
  MetricSpace.ofT0PseudoMetricSpace M

/-- The extended distance of the slice is the Riemannian length distance. -/
theorem edist_eq (x y : RiemannianSlice g) :
    edist x y = riemannianEDistOf (I := I) g ((ofManifold g).symm x) ((ofManifold g).symm y) :=
  rfl

/-- The distance of the slice is the real Riemannian length distance. -/
theorem dist_eq (x y : RiemannianSlice g) :
    dist x y = (riemannianEDistOf (I := I) g ((ofManifold g).symm x)
      ((ofManifold g).symm y)).toReal := by
  rw [dist_edist, edist_eq]

/-- Distances of points of `M`, read in the slice. -/
theorem dist_ofManifold (x y : M) :
    dist (ofManifold g x) (ofManifold g y) = (riemannianEDistOf (I := I) g x y).toReal :=
  dist_eq g _ _

/-- The metric topology of the slice is the manifold topology. -/
theorem uniformSpace_toTopologicalSpace :
    (instMetricSpace g).toUniformSpace.toTopologicalSpace = instTopologicalSpace g :=
  rfl

/-- A compact connected slice is complete. -/
instance instCompleteSpace [CompactSpace M] : CompleteSpace (RiemannianSlice g) :=
  complete_of_compact

/-- A compact connected slice is separable. -/
instance instSeparableSpace [CompactSpace M] : SeparableSpace (RiemannianSlice g) :=
  inferInstance

end RiemannianSlice

end Bamler.SmoothFlow

end
