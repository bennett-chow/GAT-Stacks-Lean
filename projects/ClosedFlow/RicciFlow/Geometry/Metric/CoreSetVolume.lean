/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreAnalyticTransport

/-! # Actual ambient volumes of corresponding measurable core sets -/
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

/-- Measurable sets entirely inside corresponding isometric cores have equal
canonical ambient volumes, including infinite volume. -/
theorem volume_eq_of_core_sets
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {S : Set M} {T : Set N} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSU : S ⊆ U) (hTV : T ⊆ V)
    (heq : ∀ x : U, (Φ x).val ∈ T ↔ x.val ∈ S) :
    riemannianVolumeMeasure J N G T = riemannianVolumeMeasure I M g S := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  obtain ⟨hmap, hmapU, hmapV⟩ := volume_core_eq_of_pullback_metric g G U V Φ hmetric
  have hU := congrArg (fun μ : Measure M => μ S) hmapU
  rw [Measure.map_apply continuous_subtype_val.measurable hS,
    Measure.restrict_apply hS, inter_eq_left.mpr hSU] at hU
  have hV := congrArg (fun μ : Measure N => μ T) hmapV
  rw [Measure.map_apply continuous_subtype_val.measurable hT,
    Measure.restrict_apply hT, inter_eq_left.mpr hTV] at hV
  have hm := congrArg (fun μ : Measure U => μ ((Subtype.val : U → M) ⁻¹' S)) hmap
  rw [Measure.map_apply Φ.symm.continuous.measurable
    (hS.preimage continuous_subtype_val.measurable)] at hm
  have hs : (Φ.symm : V → U) ⁻¹' ((Subtype.val : U → M) ⁻¹' S) =
      (Subtype.val : V → N) ⁻¹' T := by
    ext y
    change (Φ.symm y).val ∈ S ↔ y.val ∈ T
    simpa only [Φ.apply_symm_apply] using (heq (Φ.symm y)).symm
  rw [hs] at hm
  exact hV.symm.trans (hm.symm.trans hU)

end RicciFlow.Geometry.Metric
