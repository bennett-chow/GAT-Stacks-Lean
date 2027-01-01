/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreBackwardChart
import RicciFlow.Analysis.Heat.Evolving.CoreChartMass
import RicciFlow.Geometry.Operator.AdjointChartScalarBound
import RicciFlow.Geometry.Metric.Family.EndpointRestriction

/-! # One scalar bound for all supplied kernels on the same original core -/

noncomputable section
universe u v w
open Set Metric Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff NNReal ENNReal BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A fixed original core chart and positive time gap determine one scalar bound
for every supplied closed kernel, every exact core map, and every later pole.
The bound is chosen before the target manifold and metric, so it is independent
of the cap and of all geometry in its added region. The final reverse-time face
may be the original earliest time. -/
theorem exists_uniform_earlier_core_chart_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c c₁ d R r : ℝ}
    (hn : 0 < Module.finrank ℝ E) (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c < b)
    (hR : 0 < R) (hR1 : R ≤ 1) (hcc : c < c₁) (hcd : c₁ < d) (hrR : r < R)
    (U : TopologicalSpace.Opens M) (p : U)
    (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    ∃ B : ℝ≥0, ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (H' : Type w) [TopologicalSpace H']
      (J : ModelWithCorners ℝ F H') [J.Boundaryless]
      (N : Type u) [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
      [T2Space N] [CompactSpace N]
      (G : ℝ → SmoothRiemannianMetric J N) (K : KernelFunction N),
      LocallySmoothOn G (Icc a b) → IsEvolvingHeatKernel G a b K →
      ∀ (V : TopologicalSpace.Opens N) (Φ : Diffeomorph I J U V ∞),
        (∀ s ∈ Icc a b,
          Diffeomorph.pullbackMetricCross ((G s).restrictOpen V) Φ = (g s).restrictOpen U) →
        ∀ T : ℝ, -c < T → T ≤ b → ∀ x : N,
          ∀ τ ∈ Icc c₁ d, ∀ z ∈ closedBall x₀ r,
            |K x T (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm z))).val (-τ)|
              ≤ B := by
  obtain ⟨B, hB⟩ := RicciFlow.Geometry.Operator.exists_uniform_adjoint_chart_scalar_bound
    (fun s => (g s).restrictOpen U) hn hab (hg.restrictOpen hab U) had hcb.le
    hR hR1 hcc hcd hrR p x₀ hball
  refine ⟨B, ?_⟩
  intro F _ _ _ H' _ J _ N _ _ _ _ _ G K hG hK V Φ hmetric T hcT hT x
  let u := parabolicEuclideanChartRepresentation I p (fun t y => K x T (Φ y).val (-t))
  apply hB u
  · exact RicciFlow.Geometry.Operator.contDiffOn_parabolicEuclideanChartRepresentation
      _ (Icc c d) p (earlier_core_backward_contMDiffOn hK.smooth hT had hcT U V Φ x)
  · intro t ht y hy
    have hyt := hball (ball_subset_closedBall hy)
    have he := earlier_core_backward_cylinder_equation g G hab (hcc.trans hcd) hG hK
      hT had hcT U V Φ hmetric x p (parabolicPoint t y) ht hyt
    have ht' : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [parabolicChartPotentialCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space, volumeRateWithin_restrictOpen g hab hg ht']
      using he
  · intro t ht y _
    exact (hK.positive (-t) T (by linarith [ht.2]) (by linarith [ht.1]) hT x _).le
  · intro t ht
    have hQt : (toEuclidean (E := E)) ⁻¹' closedBall x₀ R ⊆ (extChartAt I p).target := by
      intro y hy
      simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hball hy
    have hh := lintegral_earlier_core_chart_le_one (g (-t)) G hK U V Φ
      (hmetric (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (by linarith [ht.2]) (by linarith [ht.1]) hT x p
      (isCompact_closedBall x₀ R) hQt ball_subset_closedBall
    convert hh using 1
    apply setLIntegral_congr_fun measurableSet_ball
    intro y hy
    dsimp only [u, parabolicEuclideanChartRepresentation]
    rw [RicciFlow.Geometry.Measure.chartDensity_restrictOpen_on_target _ U p
      (hball (ball_subset_closedBall hy))]
end RicciFlow.Analysis.Heat.Evolving
