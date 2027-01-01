/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantMetricL2
import DifferentialGeometry.Geometry.Metric.Family.UniformEquivalence

/-! Uniform geometric L² comparison along a compact continuous family of
metrics. The bound is independent of both time and the input tensor. -/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

/-- A compact continuous metric family has a single bound for the identity
on covariant tensor L² norms in both directions relative to a fixed metric. -/
theorem exists_uniform_norm_tensorCoreMetricEquiv_le
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} (hK : IsCompact K)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => metricTensorField (g t) x))
    (q : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ K,
      (∀ T : SmoothCcTensor q 0 s, ‖tensorCoreMetricEquiv q (g r) 0 s T‖ ≤ C * ‖T‖) ∧
      (∀ T : SmoothCcTensor (g r) 0 s, ‖tensorCoreMetricEquiv (g r) q 0 s T‖ ≤ C * ‖T‖) := by
  obtain ⟨L, hL, he⟩ := exists_metric_equivalence_bound_on_compact_time g hK hg q
  have hLp : 0 < L := zero_lt_one.trans_le hL
  refine ⟨Real.sqrt (Real.sqrt (L ^ Module.finrank ℝ E) * L ^ s),
    Real.sqrt_nonneg _, fun r hr => ⟨?_, ?_⟩⟩
  · exact norm_tensorCoreMetricEquiv_le_of_metric_equiv q (g r) s hL (he r hr)
  · apply norm_tensorCoreMetricEquiv_le_of_metric_equiv (g r) q s hL
    intro x v
    constructor
    · calc
        L⁻¹ * (g r).inner x v v ≤ L⁻¹ * (L * q.inner x v v) :=
          mul_le_mul_of_nonneg_left (he r hr x v).2 (inv_nonneg.mpr hLp.le)
        _ = q.inner x v v := by simp [hLp.ne']
    · have hh := mul_le_mul_of_nonneg_left (he r hr x v).1 hLp.le
      simpa only [← mul_assoc, mul_inv_cancel₀ hLp.ne', one_mul] using hh

end RicciFlow.Analysis.Sobolev
