/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CoreChartMass
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

/-! # Earlier-variable mass in the fixed original Euclidean chart -/

noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The same supplied closed kernel has weighted earlier-variable slice mass
at most one in the fixed original chart. The later pole is unrestricted, and
neither original time endpoint is removed. -/
theorem lintegral_earlier_core_chart_le_one
    (g : SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b s t : ℝ} (hK : IsEvolvingHeatKernel G a b K)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross ((G s).restrictOpen V) Φ = g.restrictOpen U)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (x : N) (p : U)
    {A Q : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hQ : IsCompact Q) (hQt : (toEuclidean (E := E)) ⁻¹' Q ⊆ (extChartAt I p).target)
    (hAQ : A ⊆ Q) :
    (∫⁻ z in A, ENNReal.ofReal
      (K x t (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm z))).val s *
        chartDensityOnE g (p : M) ((toEuclidean (E := E)).symm z))) ≤ 1 := by
  have hc : Continuous (fun y => K x t y s) := by
    have hh := hK.smooth.contMDiffOn_fixed_pole ht x
    have harg : Continuous (fun y : N => (s, y)) := continuous_const.prodMk continuous_id
    exact hh.continuousOn.comp_continuous harg (fun _ => ⟨⟨hs, hst⟩, mem_univ _⟩)
  have hi : Integrable (fun y => K x t y s) (sliceVolume G s) := by
    simpa only [mul_one] using
      hK.integrableEarlier s t hs hst ht x (fun _ => 1) continuous_const
  have heq : (∫⁻ y, ENNReal.ofReal (K x t y s) ∂sliceVolume G s) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun y => (hK.positive s t hs hst ht x y).le),
      hK.mass s t hs hst ht x, ENNReal.ofReal_one]
  exact (RicciFlow.Geometry.Measure.lintegral_euclidean_core_chart_le
    g (G s) U V Φ hmetric p hQ hQt hAQ (fun y => K x t y s) hc.measurable).trans_eq heq
end RicciFlow.Analysis.Heat.Evolving
