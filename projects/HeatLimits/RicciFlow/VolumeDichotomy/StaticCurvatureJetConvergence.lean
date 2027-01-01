/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.IntrinsicCurvatureConvergence

/-! Intrinsic all-order curvature norm convergence for ordinary smooth metrics. -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Ordinary compact smooth convergence gives uniform convergence of every
actual curvature derivative norm. -/
theorem eventually_curvDerivNorm_abs_sub_lt_of_metricCInf
    (R g : SmoothRiemannianMetric I M) (G : ℕ → SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts G g R)
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ C, |curvDerivNorm p (G j) x-curvDerivNorm p g x| < ε := by
  have hc := eventually_curvDerivNorm_abs_sub_lt R (fun _ => g) (fun j _ => G j)
    (a := 0) (b := 0) le_rfl (g.contMDiff.comp contMDiff_snd).contMDiffOn
    (fun K hK r η hη => by
      obtain ⟨N,hN⟩ := hconv K hK r η hη
      filter_upwards [eventually_ge_atTop N] with j hj
      intro t ht
      exact hN j hj) hC p hε
  filter_upwards [hc] with j hj
  exact hj 0 ⟨le_rfl,le_rfl⟩

/-- At a fixed point no additional curvature hypothesis is needed. -/
theorem curvDerivNorm_tendsto_of_metricCInf
    (R g : SmoothRiemannianMetric I M) (G : ℕ → SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts G g R) (p : ℕ) (x : M) :
    Tendsto (fun j => curvDerivNorm p (G j) x) atTop (𝓝 (curvDerivNorm p g x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (eventually_curvDerivNorm_abs_sub_lt_of_metricCInf R g G hconv isCompact_singleton p hε)
  exact ⟨N,fun j hj => by simpa only [Real.dist_eq] using hN j hj x (mem_singleton x)⟩
end RicciFlow.VolumeDichotomy
