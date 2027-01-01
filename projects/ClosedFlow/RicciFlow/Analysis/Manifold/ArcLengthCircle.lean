/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Topology.Manifold.OneManifold.IntervalOrCircle

/-! # Arc-length parametrizations of the components of a compact Riemannian 1-manifold

Every connected component of a compact boundaryless smooth one-manifold is a circle
(`DifferentialGeometry.Topology.Manifold.OneManifold.nonempty_circle_diffeomorph_of_finrank_eq_one`
together with `isOpen_connectedComponent_of_oneManifold`). With a Riemannian metric, the
component through `x` is parametrized by arc length: a smooth `ℓ`-periodic unit-speed curve
`γ : ℝ → N`, injective on `[0, ℓ)`, whose image is the component and which carries Lebesgue
measure on `[0, ℓ)` to the Riemannian volume of the component.

This file records the predicate `IsArcLengthCircle` and the generic statement
`ArcLengthCircleStatement` (an open child: the classification is in the pinned dependency,
the unit-speed reparametrization and the identification of the Riemannian volume are not).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

universe v

/-- `γ` is an arc-length parametrization, of period `ℓ`, of a connected component of the
Riemannian one-manifold `(N, g)`. -/
structure IsArcLengthCircle {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 1) N) (ℓ : ℝ) (γ : ℝ → N) :
    Prop where
  /-- The length is positive. -/
  length_pos : 0 < ℓ
  /-- The curve is `ℓ`-periodic. -/
  periodic : Function.Periodic γ ℓ
  /-- The curve is injective on a fundamental period. -/
  injOn : InjOn γ (Ico 0 ℓ)
  /-- The curve is smooth. -/
  smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ
  /-- The curve has unit speed. -/
  unit_speed : ∀ θ : ℝ, g.inner (γ θ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1) = 1
  /-- Its image is a connected component. -/
  range_eq : range γ = connectedComponent (γ 0)
  /-- Lebesgue measure on a fundamental period is carried to the Riemannian volume of the
  component. -/
  volume_eq :
    letI : MeasurableSpace N := borel N
    (riemannianVolumeMeasure (𝓡 1) N g).restrict (range γ) =
      Measure.map γ (volume.restrict (Ico 0 ℓ))

/-- **Child (arc-length circles).** Every point of a compact boundaryless Riemannian
one-manifold lies on an arc-length parametrized circle component. True: the component of
`x` is open and closed, hence a compact connected one-manifold, hence diffeomorphic to the
circle; reparametrizing a lift `ℝ → N` of the diffeomorphism by arc length gives a unit-speed
`ℓ`-periodic curve, with `ℓ` the length of the component, injective on `[0, ℓ)`; in a chart the
Riemannian volume has density `√g₁₁`, which is the arc-length element, so `γ` pushes Lebesgue
measure on `[0, ℓ)` to the volume of the component. -/
def ArcLengthCircleStatement : Prop :=
  ∀ (N : Type v) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    [IsManifold (𝓡 1) ∞ N] [T2Space N] [CompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 1) N) (x : N),
    ∃ ℓ : ℝ, ∃ γ : ℝ → N, γ 0 = x ∧ IsArcLengthCircle g ℓ γ

end RicciFlow.Analysis.Manifold
