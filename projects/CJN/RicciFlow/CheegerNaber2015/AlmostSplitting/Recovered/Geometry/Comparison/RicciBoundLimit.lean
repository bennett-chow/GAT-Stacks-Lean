/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci
import Mathlib.Topology.Order.Basic

/-! Monotonicity and asymptotically nonnegative local Ricci bounds. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Decreasing the scalar curvature lower bound preserves the same local domain. -/
theorem ricciBoundedBelowOn_mono_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {s : Set M} {a b : ℝ}
    (hab : a ≤ b) (hRic : ricciBoundedBelowOn g s b) : ricciBoundedBelowOn g s a := by
  intro x hx v
  exact (mul_le_mul_of_nonneg_right hab (metric_inner_self_nonneg g x v)).trans
    (hRic x hx v)

/-- Vanishing error in a nonnegative multiple of the Ricci bound yields every
fixed negative model bound eventually, without changing the local domains. -/
theorem eventually_local_ricci_of_error_tendsto_zero
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (s : ∀ i, Set (M i))
    {d : ℝ} (hd : 0 ≤ d) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (s i) (d * (-κ i)))
    {q : ℝ} (hq : 0 < q) :
    ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (s i) (d * (-(q ^ 2))) := by
  filter_upwards [hRic, hκ.eventually (Iio_mem_nhds (sq_pos_of_pos hq))] with i hi hκi
  exact ricciBoundedBelowOn_mono_bound
    (mul_le_mul_of_nonneg_left (neg_le_neg hκi.le) hd) hi
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
