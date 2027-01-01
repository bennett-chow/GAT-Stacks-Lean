/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.InducedSurface
import DifferentialGeometry.Geometry.Comparison.Distance.EndpointRate

/-! Squared speeds computed in the original ambient distance of the regular region. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian

/-- The squared speed may be computed from any ambient distance which locally agrees
with the smooth metric. -/
theorem tendsto_sq_dist_div_sq_of_local_metric {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space (TangentBundle I X)]
    (g : SmoothRiemannianMetric I X) (γ : ℝ → X) (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (H : ∃ U ∈ 𝓝 (γ 0), ∀ x ∈ U, ∀ y ∈ U, riemannianEDistOf g x y = edist x y) :
    Tendsto (fun t : ℝ => dist (γ t) (γ 0) ^ 2 / t ^ 2) (𝓝[>] 0)
      (𝓝 (g.inner (γ 0) (mfderiv 𝓘(ℝ) I γ 0 1) (mfderiv 𝓘(ℝ) I γ 0 1))) := by
  obtain ⟨U, hU, he⟩ := H
  have h := (riemannianEDistOf_div_tendsto_speed g γ 0 hγ).pow 2
  rw [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at h
  apply h.congr'
  filter_upwards [nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds hU)] with t ht
  rw [zero_add, he _ ht _ (mem_of_mem_nhds hU), ← dist_edist, div_pow]

/-- The corresponding squared-speed identity for a differentiable normed vector curve
also holds in the zero-dimensional horizontal factor. -/
theorem tendsto_sq_dist_div_sq_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {v : F} (h : HasDerivAt f v 0) :
    Tendsto (fun t : ℝ => dist (f t) (f 0) ^ 2 / t ^ 2) (𝓝[>] 0) (𝓝 (‖v‖ ^ 2)) := by
  apply (h.tendsto_slope_zero_right.norm.pow 2).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (show 0 < t from ht), zero_add,
    dist_eq_norm, mul_pow, inv_pow]
  ring

end DifferentialGeometry.Geometry.Riemannian
