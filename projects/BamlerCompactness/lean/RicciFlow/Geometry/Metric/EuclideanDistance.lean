/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Euclidean

/-!
# The Riemannian distance of the flat metric

`RicciFlow.Geometry.riemannianEDistOf_euclideanMetric`: on a real inner product space, the
Riemannian distance of the flat metric `euclideanMetric` is the norm distance.

Moved without change of name or statement from
`RicciFlow.Bamler.Spacetime.MyersSteenrodEuclidean`, which imports this module.
-/

open Manifold Set
open DifferentialGeometry
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Riemannian distance of the flat metric is the norm distance. -/
theorem riemannianEDistOf_euclideanMetric (x y : E) :
    riemannianEDistOf (euclideanMetric (E := E)) x y = edist x y :=
  (IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y).symm

end RicciFlow.Geometry
