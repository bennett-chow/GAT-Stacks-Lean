/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.VectorFiniteSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Squared metric norm of a finite weighted tangent-vector sum

The intrinsic length bound and scalar finite Cauchy--Schwarz give a
dimension-independent squared bound. This is a pointwise dependency for the
actual q-gradient estimate in Bamler III, arXiv:2009.03243v2, `eq_nabq2_bound_C`.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The squared metric norm of a finite weighted sum satisfies scalar
Cauchy--Schwarz, including empty subsets and arbitrary signed coefficients. -/
theorem inner_sum_smul_self_le (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (V : ι → TangentSpace I x) :
    g.inner x (∑ i ∈ s, a i • V i) (∑ i ∈ s, a i • V i) ≤
      (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, g.inner x (V i) (V i)) := by
  have hlength := g.sqrt_inner_sum_smul_le x s a V
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlength 2
  rw [Real.sq_sqrt (metric_inner_self_nonneg g x _)] at hs
  have hroot (i : ι) : (Real.sqrt (g.inner x (V i) (V i))) ^ 2 =
      g.inner x (V i) (V i) := Real.sq_sqrt (metric_inner_self_nonneg g x (V i))
  calc
    _ ≤ (∑ i ∈ s, |a i| * Real.sqrt (g.inner x (V i) (V i))) ^ 2 := hs
    _ ≤ _ := by
      simpa only [sq_abs, hroot] using Finset.sum_mul_sq_le_sq_mul_sq s
        (fun i => |a i|) (fun i => Real.sqrt (g.inner x (V i) (V i)))

end DifferentialGeometry.SmoothRiemannianMetric
