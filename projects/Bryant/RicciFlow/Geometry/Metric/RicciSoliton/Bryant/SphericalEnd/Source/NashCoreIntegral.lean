/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu and Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreFunctionIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrability and mass inequalities on an isometric core -/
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

/-- The zero extension of the pullback of an integrable function through an
isometric core is integrable. Its full integral is the original core integral. -/
theorem integrable_and_integral_of_isometric_core
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    (f : N → ℝ) (hf : Integrable f (riemannianVolumeMeasure J N G))
    (w : M → ℝ) (hw : ∀ x ∉ U, w x = 0) (he : ∀ x : U, w x.val = f (Φ x).val) :
    Integrable w (riemannianVolumeMeasure I M g) ∧
      (∫ x, w x ∂riemannianVolumeMeasure I M g) =
        ∫ y in (V : Set N), f y ∂riemannianVolumeMeasure J N G := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  obtain ⟨hmap,hmapU,hmapV⟩ := volume_core_eq_of_pullback_metric g G U V Φ hmetric
  have huo : _root_.Topology.IsOpenEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal
  have hvo : _root_.Topology.IsOpenEmbedding (Subtype.val : V → N) :=
    V.isOpen.isOpenEmbedding_subtypeVal
  have hum : MeasurableEmbedding (Subtype.val : U → M) :=
    huo.measurableEmbedding
  have hvm : MeasurableEmbedding (Subtype.val : V → N) :=
    hvo.measurableEmbedding
  have hd : MeasurableEmbedding (Φ.symm : V → U) := Φ.symm.toHomeomorph.measurableEmbedding
  have heq (y : V) : w (Φ.symm y).val = f y.val := by
    simpa only [Φ.apply_symm_apply] using he (Φ.symm y)
  have hfin := hf.integrableOn (s := (V : Set N))
  rw [IntegrableOn,← hmapV,hvm.integrable_map_iff] at hfin
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset (s := (U : Set M)) (fun x hx =>
      by_contra fun h => hx (hw x h))).mp
    rw [IntegrableOn,← hmapU,hum.integrable_map_iff,hmap,hd.integrable_map_iff]
    simpa only [Function.comp_def,heq] using hfin
  · rw [← integral_indicator V.isOpen.measurableSet]
    exact (integral_eq_of_core_values g G U V Φ hmetric hw
      (fun y hy => indicator_of_notMem hy _) (fun x => by
        rw [indicator_of_mem (Φ x).property,he])).symm

end RicciFlow.Geometry.Metric
