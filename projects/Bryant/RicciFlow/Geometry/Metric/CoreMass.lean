/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreAnalyticTransport
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Actual core mass is bounded by ambient mass -/

noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩

/-- Exact core geometry transports the actual nonnegative integral into the
ambient target. The inequality allows any extended-nonnegative integrand; no
finite-volume, integrability, smoothness or normalization hypothesis is needed. -/
theorem lintegral_core_le_of_pullback_metric
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    (f : N → ℝ≥0∞) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    (∫⁻ x : U, f (Φ x).val ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤
      ∫⁻ y, f y ∂riemannianVolumeMeasure J N G := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  dsimp only
  obtain ⟨hmap, _, hmapV⟩ := volume_core_eq_of_pullback_metric g G U V Φ hmetric
  have hopen : _root_.Topology.IsOpenEmbedding (Subtype.val : V → N) :=
    V.isOpen.isOpenEmbedding_subtypeVal
  have hemb : MeasurableEmbedding (Subtype.val : V → N) := hopen.measurableEmbedding
  have hΦ : MeasurableEmbedding (Φ.symm : V → U) :=
    Φ.symm.toHomeomorph.measurableEmbedding
  calc
    _ = ∫⁻ y : V, f y.val ∂riemannianVolumeMeasure J V (G.restrictOpen V) := by
      rw [hmap, hΦ.lintegral_map]
      simp only [Φ.apply_symm_apply]
    _ = ∫⁻ y in (V : Set N), f y ∂riemannianVolumeMeasure J N G := by
      rw [← hmapV, hemb.lintegral_map]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
end RicciFlow.Geometry.Metric
