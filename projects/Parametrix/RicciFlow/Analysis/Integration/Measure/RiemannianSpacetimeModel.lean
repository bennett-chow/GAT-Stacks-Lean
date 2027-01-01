/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral
import RicciFlow.Geometry.Metric.Family.ModelChange

/-! # The actual spacetime measure under a change of model or reference metric -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Metric
namespace DifferentialGeometry.Integral.Measure
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual changing-volume measure is independent of its reference metric.
The identity is an equality of measures, not only of selected integrals. -/
theorem riemannianSpacetimeMeasure_reference_eq
    (q q' : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    riemannianSpacetimeMeasure q g a z = riemannianSpacetimeMeasure q' g a z := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_riemannianSpacetimeMeasure q g hJ hg hKJ f hf,
    lintegral_riemannianSpacetimeMeasure q' g hJ hg hKJ f hf]

variable [I.Boundaryless]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The original changing-volume spacetime measure survives a linear model change
exactly, including both time endpoints and every measurable subset. -/
theorem riemannianSpacetimeMeasure_modelChange
    (e : E ≃L[ℝ] F) (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    riemannianSpacetimeMeasure (modelChangeMetric e q)
        (fun t => modelChangeMetric e (g t)) a z = riemannianSpacetimeMeasure q g a z := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_riemannianSpacetimeMeasure _ _ hJ
      (modelChangeMetric_contMDiffOn e g J hg) hKJ f hf,
    lintegral_riemannianSpacetimeMeasure q g hJ hg hKJ f hf]
  simp only [modelChangeMetric_volume]

end DifferentialGeometry.Integral.Measure
