/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreMass
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-! # Actual earlier-variable core mass of the same supplied closed kernel -/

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

/-- Unit earlier-variable mass on the closed target bounds the actual original
core mass. The later pole may be anywhere on that same target, including its added
region. Original earlier and later time endpoints are retained. -/
theorem lintegral_earlier_core_le_one
    (g : SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b s t : ℝ} (hK : IsEvolvingHeatKernel G a b K)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross ((G s).restrictOpen V) Φ = g.restrictOpen U)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (x : N) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    (∫⁻ y : U, ENNReal.ofReal (K x t (Φ y).val s)
      ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤ 1 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  have hi : Integrable (fun y => K x t y s) (sliceVolume G s) := by
    simpa only [mul_one] using
      hK.integrableEarlier s t hs hst ht x (fun _ => 1) continuous_const
  have heq : (∫⁻ y, ENNReal.ofReal (K x t y s) ∂sliceVolume G s) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun y => (hK.positive s t hs hst ht x y).le),
      hK.mass s t hs hst ht x, ENNReal.ofReal_one]
  exact (RicciFlow.Geometry.Metric.lintegral_core_le_of_pullback_metric g (G s)
    U V Φ hmetric (fun y => ENNReal.ofReal (K x t y s))).trans_eq heq
end RicciFlow.Analysis.Heat.Evolving
