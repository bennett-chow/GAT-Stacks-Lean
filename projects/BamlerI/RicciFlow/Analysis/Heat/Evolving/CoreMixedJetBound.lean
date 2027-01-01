/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreScalarBound
import RicciFlow.Geometry.Operator.AdjointChartJetBound

/-! # All earlier-variable mixed jets uniformly over supplied closed kernels -/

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

/-- Every finite earlier-variable mixed jet of the same supplied kernel has
one bound chosen before the target manifold, metric, kernel, core map and later
pole. The actual time jets are within the displayed closed reverse-time interval,
including the face corresponding to the original earliest time. -/
theorem exists_uniform_earlier_core_chart_mixed_jet_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c c₁ d R r : ℝ}
    (hn : 0 < Module.finrank ℝ E) (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c < b)
    (hr : 0 < r) (hR1 : R ≤ 1) (hcc : c < c₁) (hcd : c₁ < d) (hrR : r < R)
    (U : TopologicalSpace.Opens M) (p : U)
    (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (k m : ℕ) :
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
            ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
              (fun s => K x T
                (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm y))).val (-s))
              (Icc c₁ d) τ) z‖ ≤ B := by
  let c₀ := (c + c₁) / 2
  let R₀ := (R + r) / 2
  have hcc₀ : c < c₀ := by dsimp [c₀]; linarith
  have hc₀c : c₀ < c₁ := by dsimp [c₀]; linarith
  have hrR₀ : r < R₀ := by dsimp [R₀]; linarith
  have hR₀R : R₀ < R := by dsimp [R₀]; linarith
  have hball₀ := (closedBall_subset_closedBall hR₀R.le).trans hball
  obtain ⟨M₀, hM₀⟩ := exists_uniform_earlier_core_chart_bound
    g hn hab hg had hcb (hr.trans hrR) hR1 hcc₀ (hc₀c.trans hcd) hR₀R U p x₀ hball
  obtain ⟨B, hB⟩ := RicciFlow.Geometry.Operator.exists_uniform_adjoint_chart_mixed_jet_bound
    (fun s => (g s).restrictOpen U) hab (hg.restrictOpen hab U) had
    (show -c₀ ≤ b by linarith) hc₀c hcd hrR₀ M₀.coe_nonneg p x₀ hball₀ k m
  refine ⟨B, ?_⟩
  intro F _ _ _ H' _ J _ N _ _ _ _ _ G K hG hK V Φ hmetric T hcT hT x
  let u := parabolicEuclideanChartRepresentation I p (fun t y => K x T (Φ y).val (-t))
  have hc₀T : -c₀ < T := by linarith
  apply hB u
  · exact RicciFlow.Geometry.Operator.contDiffOn_parabolicEuclideanChartRepresentation
      _ (Icc c₀ d) p (earlier_core_backward_contMDiffOn hK.smooth hT had hc₀T U V Φ x)
  · intro t ht y hy
    have hyt := hball₀ (ball_subset_closedBall hy)
    have he := earlier_core_backward_cylinder_equation g G hab (hc₀c.trans hcd) hG hK
      hT had hc₀T U V Φ hmetric x p (parabolicPoint t y) ht hyt
    have ht' : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [parabolicChartPotentialCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space, volumeRateWithin_restrictOpen g hab hg ht']
      using he
  · exact hM₀ F H' J N G K hG hK V Φ hmetric T hcT hT x
end RicciFlow.Analysis.Heat.Evolving
