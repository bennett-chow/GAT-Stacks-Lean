/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalSourceDomains
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter

/-! # Automatic continuity of the canonical model's ordinary spatial jets -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]

omit [CompleteSpace E] in
/-- On every chart strictly before canonical time one, all spatial coefficient
jets of the actual canonical metric family are jointly continuous, including
on closed parameter sets. This is model regularity, not convergence input. -/
theorem canonicalMetricFamily_spatial_chart_jets_continuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f)
    {J : Set ℝ} (hJ : J ⊆ Iio 1) (p : M) {W : Set E}
    (hW : IsOpen W) (hWt : W ⊆ (extChartAt 𝓘(ℝ, E) p).target)
    (i j : Fin (Module.finrank ℝ E)) (r : ℕ) :
    ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ r
      (chartGramOnE (canonicalMetricFamily g f 1 hn.1 hn.2.1 z.1) p i j) z.2)
      (J ×ˢ W) := by
  let D := RealTimeInterval.ancient 1
  have hD : D.carrier ⊆ canonicalTimeDomain 1 := by
    intro t ht
    have ht' : t < 1 := by simpa only [D, RealTimeInterval.ancient_carrier, mem_Iio] using ht
    change 0 < 1 - 1 * t
    linarith
  have hS := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1 D hD
  have hreg : J ⊆ D.regular := by
    simpa only [D, RealTimeInterval.ancient_regular] using hJ
  have hgram := hS.smoothMetric.chartGramOnE_contDiffOn hreg p i j
  have hgramW := hgram.mono (prod_mono_right (interior_maximal hWt hW))
  let G : ℝ → E → ℝ := fun t y =>
    chartGramOnE (canonicalMetricFamily g f 1 hn.1 hn.2.1 t) p i j y
  have hfinite : ContDiffOn ℝ (r : WithTop ℕ∞) (Function.uncurry G) (J ×ˢ W) :=
    hgramW.of_le (by exact_mod_cast le_top)
  exact (ContDiffOn.iteratedFDeriv_snd (G := G) (m := 0) (n := (r : WithTop ℕ∞))
    hfinite hW r (by simp)).continuousOn

end RicciFlow.VolumeDichotomy
