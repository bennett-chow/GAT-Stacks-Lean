/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.LocalPullDistance
import Mathlib.Topology.LocallyConstant.Basic

/-! # Local two-point distances and uniqueness of locally determined markings -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint

/-- An injective local metric isometry preserves every pair distance on some
neighborhood of any chosen point. Qin's restriction-distance theorem controls
paths allowed to exit the target image. -/
theorem exists_nhds_pair_distance_of_localPullMetric
    {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [T2Space N] [RegularSpace N]
    (G : SmoothRiemannianMetric J N) (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f)
    (hi : Function.Injective f) (p : M) :
    ∃ O ∈ 𝓝 p, ∀ x ∈ O, ∀ y ∈ O, riemannianEDistOf (localPullMetric G f hf) x y =
      riemannianEDistOf G (f x) (f y) := by
  let Φ := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage f hf hi
  obtain ⟨U,hU,hUdist⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq G hf.image (Φ p)
  refine ⟨f ⁻¹' U,hf.contMDiff.continuous.continuousAt.preimage_mem_nhds hU,?_⟩
  intro x hx y hy
  have hmetric : localPullMetric G f hf = pullbackMetricOfInjectiveLocalDiffeomorph G f hf hi := by
    ext z a b
    rw [localPullMetric_inner, pullbackMetricOfInjectiveLocalDiffeomorph_inner]
  rw [hmetric, pullbackMetricOfInjectiveLocalDiffeomorph, edistOf_pullbackMetricCross]
  exact hUdist (Φ x) (Φ y) hx hy

/-- Unique labels fitting a neighborhood glue to a locally constant label on
the whole space. The label can later be read on each connected carrier piece. -/
theorem exists_locallyConstant_of_unique_germ {X A : Type*} [TopologicalSpace X]
    (P : A → X → Prop) (h : ∀ x, ∃! a, ∀ᶠ y in 𝓝 x, P a y) :
    ∃ f : X → A, IsLocallyConstant f ∧ ∀ x, P (f x) x := by
  choose f hf using fun x => (h x).exists
  refine ⟨f,(IsLocallyConstant.iff_eventually_eq _).mpr ?_,fun x => mem_of_mem_nhds (hf x)⟩
  intro x
  filter_upwards [(hf x).eventually_nhds] with y hy
  exact (h y).unique (hf y) hy

end BryantBlueprint
