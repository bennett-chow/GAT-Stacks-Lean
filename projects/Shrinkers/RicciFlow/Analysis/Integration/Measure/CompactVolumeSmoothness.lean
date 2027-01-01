/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.CompactVolumeEvolution
import RicciFlow.Analysis.Calculus.LinearOdeSmoothness
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothnessScalar

/-! # Smooth normalized volume along a compact constant-scalar-curvature flow -/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

theorem inverse_volume_contDiffOn_of_ricciFlow_constant_scalar
    (g : ℝ → SmoothRiemannianMetric I M) {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (hpde : ∀ t ∈ U, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x X Y) (-2 * ricciTensor (g t) x X Y) t)
    (hR : ∀ t ∈ U, ∀ x y : M, metricScalarAt (g t) x = metricScalarAt (g t) y) :
    ContDiffOn ℝ ∞ (fun t => (((riemannianMeasureFamily g t) univ).toReal)⁻¹) U := by
  classical
  let p : M := Classical.choice inferInstance
  have hscalar : ContDiffOn ℝ ∞ (fun t => metricScalarAt (g t) p) U := by
    have hs := chartScalar_contDiffOn_of_contMDiffOn g hg p
    have hm : MapsTo (fun t : ℝ => (t, extChartAt I p p)) U
        (U ×ˢ interior (extChartAt I p).target) := by
      intro t ht
      exact ⟨ht, chartLeviCivitaGoodSet_extChartAt_mem_interior
        (self_mem_chartLeviCivitaGoodSet (I := I) p)⟩
    have hh := hs.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) hm
    change ContDiffOn ℝ ∞ (fun t => metricScalarAt (g t)
      ((extChartAt I p).symm (extChartAt I p p))) U at hh
    simpa only [(extChartAt I p).left_inv (mem_extChartAt_source p)] using hh
  apply RicciFlow.Analysis.contDiffOn_of_hasDerivAt_mul hU hscalar
  intro t ht
  simpa only [div_eq_mul_inv] using
    hasDerivAt_inverse_volume_of_ricciFlow_constant_scalar g hU hg ht (hpde t ht)
      (fun x => hR t ht x p)

end DifferentialGeometry.Integral.Measure
