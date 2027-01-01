/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreAnalyticTransport
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Canonical volume integrals of functions agreeing through an isometric core -/
noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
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

/-- Functions supported in the two isometric cores and having the same values
under the retained identification have equal actual ambient volume integrals.
This also applies to absolute values and products with transported tests. -/
theorem integral_eq_of_core_values
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {f : M → ℝ} {q : N → ℝ}
    (hf : ∀ x ∉ U, f x = 0) (hq : ∀ y ∉ V, q y = 0)
    (heq : ∀ x : U, q (Φ x).val = f x.val) :
    (∫ y, q y ∂riemannianVolumeMeasure J N G) =
      ∫ x, f x ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  obtain ⟨hmap, hmapU, hmapV⟩ := volume_core_eq_of_pullback_metric g G U V Φ hmetric
  have hopenU : _root_.Topology.IsOpenEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal
  have hopenV : _root_.Topology.IsOpenEmbedding (Subtype.val : V → N) :=
    V.isOpen.isOpenEmbedding_subtypeVal
  have hembU : MeasurableEmbedding (Subtype.val : U → M) := hopenU.measurableEmbedding
  have hembV : MeasurableEmbedding (Subtype.val : V → N) := hopenV.measurableEmbedding
  have hΦ : MeasurableEmbedding (Φ.symm : V → U) :=
    Φ.symm.toHomeomorph.measurableEmbedding
  calc
    _ = ∫ y in (V : Set N), q y ∂riemannianVolumeMeasure J N G :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hq).symm
    _ = ∫ y : V, q y.val ∂riemannianVolumeMeasure J V (G.restrictOpen V) := by
      rw [← hmapV, hembV.integral_map]
    _ = ∫ y : V, f (Φ.symm y).val
        ∂riemannianVolumeMeasure J V (G.restrictOpen V) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simpa only [Φ.apply_symm_apply] using heq (Φ.symm y)
    _ = ∫ x : U, f x.val ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
      rw [hmap, hΦ.integral_map]
    _ = ∫ x in (U : Set M), f x ∂riemannianVolumeMeasure I M g := by
      rw [← hmapU, hembU.integral_map]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hf

end RicciFlow.Geometry.Metric
