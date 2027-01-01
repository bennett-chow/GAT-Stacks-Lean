/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import IntrinsicVolume

/-! # Physical chart measures of the adapted volume

Map the weighted volume only after restricting to the chart source.
The basis Haar measure on the chart target uses the same basis as the
Gram determinant. No measurability is required outside the chart.
-/

noncomputable section
open Set Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [FiniteDimensional ℂ F] [T2Space V] [SigmaCompactSpace V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

omit [IsManifold 𝓘(ℂ, F) ∞ V] [FiniteDimensional ℂ F] [T2Space V]
  [SigmaCompactSpace V] [ChartedSpace F V] [NormedSpace ℂ F] in
private theorem map_weight (μ : Measure V) (c : OpenPartialHomeomorph V F)
    (w : V → ℝ) (hw : Continuous w) :
    Measure.map c ((μ.withDensity (fun v => ENNReal.ofReal (w v))).restrict c.source) =
      (Measure.map c (μ.restrict c.source)).withDensity
        (fun z => ENNReal.ofReal (w (c.symm z))) := by
  rw [restrict_withDensity c.open_source.measurableSet]
  let ν := μ.restrict c.source
  let W := fun v => ENNReal.ofReal (w v)
  let Z := fun z => W (c.symm z)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp hw.measurable
  have hc : AEMeasurable c ν := c.continuousOn.aemeasurable c.open_source.measurableSet
  have hZ : AEMeasurable Z (Measure.map c ν) := by
    have hmt : (Measure.map c ν).restrict c.target = Measure.map c ν := by
      apply Measure.restrict_eq_self_of_ae_mem
      apply (ae_map_iff hc c.open_target.measurableSet).mpr
      exact (ae_restrict_mem c.open_source.measurableSet).mono (fun _ hx => c.map_source hx)
    rw [← hmt]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((hw.comp_continuousOn c.symm.continuousOn).aemeasurable c.open_target.measurableSet)
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ z, f z ∂Measure.map c (ν.withDensity W)) =
    ∫⁻ z, f z ∂(Measure.map c ν).withDensity Z
  rw [lintegral_map' hf.aemeasurable (hc.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hZ hf.aemeasurable,
    lintegral_map' (hZ.mul hf.aemeasurable) hc]
  erw [
    lintegral_withDensity_eq_lintegral_mul₀ hW.aemeasurable (hf.comp_aemeasurable hc)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
  simp only [Pi.mul_apply, Z, Function.comp_apply, c.left_inv hx]

/-- The entire measure in any maximal holomorphic chart. -/
theorem map_adapted_volume (h : SmoothRiemannianMetric II V)
    {R : V → ℝ} (hR : Continuous R) (c : OpenPartialHomeomorph V F)
    (hc : c ∈ IsManifold.maximalAtlas IC ∞ V)
    {m : ℕ} (e : Module.Basis (Fin m) ℝ F) :
    Measure.map c ((adaptedVolume h R).restrict c.source) =
      (e.addHaar.restrict c.target).withDensity
        (fun z => ENNReal.ofReal (R (c.symm z) * (((Module.finrank ℂ F).factorial : ℝ) *
          MixedTrace.chartGramDensity h c e z))) := by
  let n := ((Module.finrank ℂ F).factorial : ℝ)
  have hw : Continuous (fun v => n * R v) := continuous_const.mul hR
  have hwm : AEMeasurable (fun z => ENNReal.ofReal (n * R (c.symm z)))
      (e.addHaar.restrict c.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hw.comp_continuousOn c.symm.continuousOn).aemeasurable c.open_target.measurableSet)
  have hg : AEMeasurable (fun z => ENNReal.ofReal (MixedTrace.chartGramDensity h c e z))
      (e.addHaar.restrict c.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((MixedTrace.chartGramDensity_continuousOn h c hc e).aemeasurable c.open_target.measurableSet)
  unfold adaptedVolume
  rw [map_weight _ c _ hw, MixedTrace.map_riemannianVolumeMeasure_chart h c hc e,
    ← withDensity_mul₀ hg hwm]
  congr 1
  funext z
  have hp : 0 ≤ MixedTrace.chartGramDensity h c e z := Real.sqrt_nonneg _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hp]
  congr 1
  dsimp only [n]
  ring

/-- In the preferred chart this is exactly the function used for the
curvature and scalar speed computations. -/
theorem map_adapted_density (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    {R : V → ℝ} (hR : Continuous R) (v : V) :
    let c := chartAt F v
    Measure.map c ((adaptedVolume h R).restrict c.source) =
      ((complexRealBasis (E := F) E).addHaar.restrict c.target).withDensity
        (fun z => ENNReal.ofReal (adaptedDensity E h R v z)) :=
  map_adapted_volume h hR (chartAt F v) (IsManifold.chart_mem_maximalAtlas v)
    (complexRealBasis (E := F) E)

end MMPCheck
end
