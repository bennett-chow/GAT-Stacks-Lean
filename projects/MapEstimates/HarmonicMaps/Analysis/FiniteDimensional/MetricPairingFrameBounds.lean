/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Analysis.InnerProductSpace.Dual


/-! # Metric pairings against the image of an orthonormal frame

The scalar dual norm gives a dimension-free energy bound. The norm on the
target tangent space is never identified with its Riemannian metric norm.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.SmoothRiemannianMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The sum of squared metric pairings is bounded by the squared differential
bound, with no source-dimension factor. -/
theorem sum_sq_pairing_le_of_norm_bound
    {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I M) (x : M)
    (b : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] TangentSpace I x)
    (G : TangentSpace I x) {β : ℝ} (hβ : 0 ≤ β)
    (hA : ∀ w, Real.sqrt (g.inner x (A w) (A w)) ≤ β * ‖w‖) :
    (∑ i, (g.inner x G (A (b i))) ^ 2) ≤ β ^ 2 * g.inner x G G := by
  let L : V →L[ℝ] ℝ := (g.inner x G).comp A
  have hL : ‖L‖ ≤ β * Real.sqrt (g.inner x G G) := by
    apply L.opNorm_le_bound (mul_nonneg hβ (Real.sqrt_nonneg _))
    intro w
    change ‖g.inner x G (A w)‖ ≤ _
    rw [Real.norm_eq_abs]
    calc |g.inner x G (A w)|
        ≤ Real.sqrt (g.inner x G G) *
            Real.sqrt (g.inner x (A w) (A w)) :=
          abs_metric_inner_le_sqrt_metric_quadratic g x G (A w)
      _ ≤ Real.sqrt (g.inner x G G) * (β * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hA w) (Real.sqrt_nonneg _)
      _ = (β * Real.sqrt (g.inner x G G)) * ‖w‖ := by ring
  have hs := pow_le_pow_left₀ (norm_nonneg L) hL 2
  rw [b.norm_dual L, mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g x G)] at hs
  exact hs

/-- Summing the scalar estimate over target components introduces no
target-component count into its constant. -/
theorem sum_sum_sq_pairing_le_of_norm_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] TangentSpace I x)
    (G : κ → TangentSpace I x) {β : ℝ} (hβ : 0 ≤ β)
    (hA : ∀ w, Real.sqrt (g.inner x (A w) (A w)) ≤ β * ‖w‖) :
    (∑ a, ∑ i, (g.inner x (G a) (A (b i))) ^ 2) ≤
      β ^ 2 * ∑ a, g.inner x (G a) (G a) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => sum_sq_pairing_le_of_norm_bound g x b A (G a) hβ hA

end DifferentialGeometry.SmoothRiemannianMetric
end
