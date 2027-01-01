/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Metric length of a finite weighted tangent-vector sum

The intrinsic triangle inequality retains absolute values of arbitrary real
coefficients. It supplies the signed Gram-remainder estimate in Bamler III,
arXiv:2009.03243v2, `eq_nabq_nabyi_computation`.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual metric length of a finite weighted sum is bounded by the
sum of the weighted lengths, including empty sums and negative coefficients. -/
theorem sqrt_inner_sum_smul_le (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (V : ι → TangentSpace I x) :
    Real.sqrt (g.inner x (∑ i ∈ s, a i • V i) (∑ i ∈ s, a i • V i)) ≤
      ∑ i ∈ s, |a i| * Real.sqrt (g.inner x (V i) (V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hs : Real.sqrt (g.inner x (a i • V i) (a i • V i)) =
          |a i| * Real.sqrt (g.inner x (V i) (V i)) := by
        rw [g.metric_inner_smul_self, Real.sqrt_mul (sq_nonneg (a i)), Real.sqrt_sq_eq_abs]
      exact (g.gNorm_add_le x (a i • V i) (∑ j ∈ s, a j • V j)).trans
        (add_le_add hs.le ih)

end DifferentialGeometry.SmoothRiemannianMetric
