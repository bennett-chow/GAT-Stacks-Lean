/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ChartGramContinuity

/-! # Actual changing-volume Tonelli on a closed Ricci-flow band

Only the locally smooth closed-band metric condition is used. Joint smoothness
outside the band is not added as a geometric assumption.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) M q) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q

/-- The globally zero-extended actual volume density is measurable from the
native closed-band metric regularity alone. -/
theorem closedPast_measurable_spacetimeDensity
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {a b : ℝ} (hab : a ≤ b)
    (hG : MetricFamilyLocallySmoothOn G a b) :
    Measurable (fun z => (riemannianSpacetimeDensity q G a b z : ℝ≥0∞)) := by
  classical
  have hmetric := (hG.metricFamilySmoothOn hab).metricTensor_cont
  have hc : ContinuousOn (fun z : ℝ × M => riemannianVolumeDensity q (G z.1) z.2)
      (Icc a b ×ˢ univ) :=
    riemannianVolumeDensity_family_continuousOn q G hmetric.continuousOn_chartGram
  have hn : ContinuousOn (fun p : ℝ × M =>
      (⟨riemannianVolumeDensity q (G p.1) p.2,
        (riemannianVolumeDensity_pos q (G p.1) p.2).le⟩ : ℝ≥0)) (Icc a b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    exact hc.subtype_mk _
  have hm := hn.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0)))
    (measurableSet_Icc.prod MeasurableSet.univ)
  have he : riemannianSpacetimeDensity q G a b =
      (Icc a b ×ˢ univ).piecewise (fun p : ℝ × M =>
        (⟨riemannianVolumeDensity q (G p.1) p.2,
          (riemannianVolumeDensity_pos q (G p.1) p.2).le⟩ : ℝ≥0)) (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ Icc a b ×ˢ (univ : Set M)
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact indicator_of_mem hp _
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      exact indicator_of_notMem hp _
  have hmeas : Measurable (riemannianSpacetimeDensity q G a b) := he.symm ▸ hm
  exact hmeas.coe_nnreal_ennreal

/-- The actual weighted spacetime measure has exactly the original changing
slice volumes on the closed band; no product-measure surrogate is substituted. -/
theorem closedPast_lintegral_spacetime_of_locallySmooth
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {a b : ℝ} (hab : a ≤ b)
    (hG : MetricFamilyLocallySmoothOn G a b) (F : ℝ × M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂riemannianSpacetimeMeasure q G a b) =
      ∫⁻ t in Icc a b, ∫⁻ x, F (t,x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) := by
  let ρ := riemannianSpacetimeDensity q G a b
  have hρ := closedPast_measurable_spacetimeDensity q G hab hG
  rw [riemannianSpacetimeMeasure,spacetimeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hρ hF,
    MeasureTheory.lintegral_prod _ (hρ.mul hF).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [riemannianVolumeMeasure_eq_spacetimeDensity q G ht]
  have hρt : Measurable (fun x : M => (ρ (t,x) : ℝ≥0∞)) :=
    hρ.comp (measurable_const.prodMk measurable_id)
  have hFt : Measurable (fun x : M => F (t,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_withDensity_eq_lintegral_mul _ hρt hFt).symm

end RicciFlow.VolumeDichotomy
