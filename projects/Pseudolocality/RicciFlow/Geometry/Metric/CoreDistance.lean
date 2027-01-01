/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.MapDistance
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-!
# Ambient distances on a metric core

An actual metric-preserving diffeomorphism between open subsets sends a source
point at distance less than a contained-ball radius to a target point within
the same radius. If a global tangent contraction is a left inverse on that
core, ambient distances agree on the inner third of a source ball contained
in the core.

The proofs combine canonical restricted-distance and diffeomorphism-pullback
identities with the general distance contraction theorem. No completeness,
minimizing geodesic, Ricci equation or compactness is assumed. Equality of an
entire target ball still requires proving that short target paths remain in
the core; neither theorem silently supplies that additional assertion.
-/

noncomputable section
open Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- A metric-preserving open-core map preserves the strict radius bound when
the source ball is contained in its domain. -/
theorem riemannianEDistOf_map_lt_of_pullback_eq_of_ball_subset
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : U ≃ₘ⟮I, J⟯ V)
    (hcore : Diffeomorph.pullbackMetricCross (h.restrictOpen V) Φ = g.restrictOpen U)
    (p q : U) {r : ℝ} (hball : riemannianBallOf g p.val r ⊆ U)
    (hq : riemannianEDistOf g p q < ENNReal.ofReal r) :
    riemannianEDistOf h (Φ p).val (Φ q).val < ENNReal.ofReal r := by
  calc
    _ ≤ riemannianEDistOf (h.restrictOpen V) (Φ p) (Φ q) :=
      riemannianEDistOf_le_restrictOpen h V (Φ p) (Φ q)
    _ = riemannianEDistOf (g.restrictOpen U) p q := by
      rw [← edistOf_pullbackMetricCross, hcore]
    _ < _ :=
      riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
        g U p q hball hq

/-- A metric-preserving core with a contracting global left inverse preserves
ambient distances on an inner-third ball. Completeness is not required. -/
theorem riemannianEDistOf_eq_of_pullback_eq_of_inner_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : U ≃ₘ⟮I, J⟯ V)
    (hcore : Diffeomorph.pullbackMetricCross (h.restrictOpen V) Φ = g.restrictOpen U)
    {π : N → M} (hπ : ContMDiff J I 1 π)
    (hbound : ∀ (z : N) (v : TangentSpace J z),
      g.inner (π z) (mfderiv J I π z v) (mfderiv J I π z v) ≤ h.inner z v v)
    (hsection : ∀ x : U, π (Φ x).val = x.val)
    (p : M) (c : ℝ≥0) (hball : {q | riemannianEDistOf g p q < c} ⊆ U)
    (x y : U) (hx : riemannianEDistOf g p x < (c / 3 : ℝ≥0))
    (hy : riemannianEDistOf g p y < (c / 3 : ℝ≥0)) :
    riemannianEDistOf h (Φ x).val (Φ y).val = riemannianEDistOf g x y := by
  apply le_antisymm
  · calc
      _ ≤ riemannianEDistOf (h.restrictOpen V) (Φ x) (Φ y) :=
        riemannianEDistOf_le_restrictOpen h V (Φ x) (Φ y)
      _ = riemannianEDistOf (g.restrictOpen U) x y := by
        rw [← edistOf_pullbackMetricCross, hcore]
      _ = _ := riemannianEDistOf_restrictOpen_eq_of_ball_subset
        g U p c hball x y hx hy
  · simpa only [hsection] using
      riemannianEDistOf_map_le_of_inner_le h g hπ hbound (Φ x).val (Φ y).val
end RicciFlow.Geometry.Metric
