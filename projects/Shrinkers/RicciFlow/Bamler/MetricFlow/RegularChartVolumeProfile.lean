/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartParabolicMeasurability
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.TimeIntegral
/-! # Measurability of genuine time-dependent regular-chart volumes -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology Manifold ContDiff
universe u
namespace Bamler.MetricFlow
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf

/-- Jointly Borel chart sets have measurable genuine evolving spatial volumes. -/
theorem RegularChart.measurable_volume_sections
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)
    (hop : IsOpen φ.times) {E : Set (φ.Carrier × φ.times)} (hE : MeasurableSet E) :
    Measurable (fun t : φ.times =>
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) {x | (x, t) ∈ E}) := by
  classical
  let : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  have hg := RicciFlow.Analysis.Heat.Evolving.contMDiffOn_of_forall_metricFamilySmoothOn
    (g := φ.metric) hop (fun a b hab hsub =>
      (φ.isRicciFlowOn.locallySmooth a (hsub (left_mem_Icc.mpr hab.le))
        b (hsub (right_mem_Icc.mpr hab.le)) hab.le).metricFamilySmoothOn hab.le)
  have hmap : Continuous (fun z : φ.times × φ.Carrier => ((z.1 : ℝ), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hgram (α : φ.Carrier) (i j : Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin φ.dim)))) :
      ContinuousOn (fun z : φ.times × φ.Carrier =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (φ.metric z.1) α z.2 i j)
        (univ ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin φ.dim))
          (TangentSpace (𝓡 φ.dim)) α).baseSet) := by
    have hc : ContinuousOn (fun z : ℝ × φ.Carrier =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (φ.metric z.1) α z.2 i j)
        (φ.times ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin φ.dim))
          (TangentSpace (𝓡 φ.dim)) α).baseSet) :=
      (DifferentialGeometry.Geometry.Curvature.chartGramMatrix_joint_contMDiffOn
        (IP := 𝓘(ℝ, ℝ)) (I := 𝓡 φ.dim) (M := φ.Carrier) (n := ⊤)
        φ.metric φ.times hg α i j).continuousOn
    exact hc.comp (f := fun z : φ.times × φ.Carrier => ((z.1 : ℝ), z.2))
      hmap.continuousOn (fun z hz => ⟨z.1.property, hz.2⟩)
  have hρ : Continuous (fun z : φ.times × φ.Carrier =>
      riemannianVolumeDensity (φ.metric 0) (φ.metric z.1) z.2) := by
    rw [← continuousOn_univ]
    simpa only [univ_prod_univ] using
      riemannianVolumeDensity_family_continuousOn (φ.metric 0)
        (fun t : φ.times => φ.metric t) hgram
  let μ := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric 0)
  let : SigmaFinite μ :=
    riemannianVolumeMeasure_sigmaFinite (I := 𝓡 φ.dim) (M := φ.Carrier) (φ.metric 0)
  let S : Set (φ.times × φ.Carrier) := Prod.swap ⁻¹' E
  have hS : MeasurableSet S := measurable_swap hE
  let f : φ.times × φ.Carrier → ℝ≥0∞ := S.indicator
    (fun z => ENNReal.ofReal (riemannianVolumeDensity (φ.metric 0) (φ.metric z.1) z.2))
  have hf : Measurable f := hρ.measurable.ennreal_ofReal.indicator hS
  have hm : Measurable (fun t : φ.times => ∫⁻ x, f (t, x) ∂μ) := hf.lintegral_prod_right'
  convert hm using 1
  funext t
  symm
  have hEt : MeasurableSet {x : φ.Carrier | (x, t) ∈ E} :=
    (measurable_id.prodMk measurable_const) hE
  rw [riemannianVolumeMeasure_eq_withDensity (φ.metric 0) (φ.metric t),
    withDensity_apply _ hEt]
  change (∫⁻ x, {x : φ.Carrier | (x, t) ∈ E}.indicator
    (fun x => ENNReal.ofReal (riemannianVolumeDensity (φ.metric 0) (φ.metric t) x)) x ∂μ) = _
  exact lintegral_indicator hEt _

end Bamler.MetricFlow
