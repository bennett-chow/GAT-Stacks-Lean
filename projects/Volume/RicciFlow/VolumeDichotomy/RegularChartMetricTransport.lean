/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.OpenEmbedding
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition

/-! # Transport of smooth convergence across a fixed chart overlap -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d d' : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [IsManifold (𝓡 d) ∞ X] [T2Space X] [SigmaCompactSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin d')) Y] [IsManifold (𝓡 d') ∞ Y] [T2Space Y]

/-- All covariant derivatives converge on the same compact sets after a
fixed, injective local diffeomorphism between possibly different chart models. -/
theorem regularSlice_metric_convergence_precomp
    (f : X → Y) (hf : IsLocalDiffeomorph (𝓡 d) (𝓡 d') ∞ f) (hi : Function.Injective f)
    (G : ℕ → SmoothRiemannianMetric (𝓡 d') Y) (g : SmoothRiemannianMetric (𝓡 d') Y)
    (h : MetricCInfConvergenceOnCompacts G g g) :
    MetricCInfConvergenceOnCompacts (fun n => localPullMetric (G n) f hf)
      (localPullMetric g f hf) (localPullMetric g f hf) := by
  have he (k : SmoothRiemannianMetric (𝓡 d') Y) :
      localPullMetric k f hf = pullbackMetricOfInjectiveLocalDiffeomorph k f hf hi := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner, pullbackMetricOfInjectiveLocalDiffeomorph_inner]
  intro C hC m ε hε
  have hC' := hC.image hf.contMDiff.continuous
  obtain ⟨n, hn⟩ := h (f '' C) hC' m (ε / 2) (half_pos hε)
  refine ⟨n, fun i hi' => ?_⟩
  refine (metricDerivNormSupOn_le_of_forall C m _ _ _ (ε / 2) (half_pos hε).le ?_).trans_lt
    (half_lt_self hε)
  intro j hj x hx
  change metricDerivNorm j (localPullMetric (G i) f hf) (localPullMetric g f hf)
    (localPullMetric g f hf) x ≤ ε / 2
  rw [he (G i), he g, metricDerivNorm_pullbackMetricOfInjectiveLocalDiffeomorph]
  exact (derivNorm_le_sup hC' hj (G i) g g (mem_image_of_mem _ hx)).trans (hn i hi').le

end RicciFlow.VolumeDichotomy
