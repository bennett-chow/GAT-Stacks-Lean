/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic
import RicciFlow.MeasureTheory.MetricVariance.Moments
/-! # Integrable ambient costs from finite variance
Actual coupling marginals and finite centered moments make every isometric
cross-distance integrable. Real and nonnegative integrals agree.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory
/-- Every coupling of two finite-variance probabilities has finite cross-cost in
every isometric ambient. -/
theorem lintegral_cross_edist_ne_top_of_metricVariance_ne_top
    {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [MetricSpace Z] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {q : Measure (X × Y)} (hq : q.IsCoupling (μ : Measure X) ν)
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g)
    (hμ : metricVariance (μ : Measure X) μ ≠ ∞)
    (hν : metricVariance (ν : Measure Y) ν ≠ ∞) :
    (∫⁻ p, edist (f p.1) (g p.2) ∂q) ≠ ∞ := by
  obtain ⟨x⟩ := μ.nonempty
  obtain ⟨y⟩ := ν.nonempty
  have hμx := metricMeanDistance_ne_top_of_metricVariance_ne_top
    (Measure.dirac x) (μ : Measure X)
    (metricVariance_dirac_left_ne_top_of_self_ne_top (μ : Measure X) hμ x)
  have hνy := metricMeanDistance_ne_top_of_metricVariance_ne_top
    (Measure.dirac y) (ν : Measure Y)
    (metricVariance_dirac_left_ne_top_of_self_ne_top (ν : Measure Y) hν y)
  have hx : (∫⁻ z, edist z x ∂(μ : Measure X)) ≠ ∞ := by
    simpa only [metricMeanDistance, lintegral_dirac, edist_comm] using hμx
  have hy : (∫⁻ z, edist y z ∂(ν : Measure Y)) ≠ ∞ := by
    simpa only [metricMeanDistance, lintegral_dirac] using hνy
  let := hq.isProbabilityMeasure
  have hbound : (∫⁻ p, edist (f p.1) (g p.2) ∂q) ≤
      (∫⁻ z, edist z x ∂(μ : Measure X)) + edist (f x) (g y) +
        ∫⁻ z, edist y z ∂(ν : Measure Y) := by
    calc
      _ ≤ ∫⁻ p, edist p.1 x + edist (f x) (g y) + edist y p.2 ∂q := by
        apply lintegral_mono
        intro p
        simpa only [hf.edist_eq, hg.edist_eq] using
          edist_triangle4 (f p.1) (f x) (g y) (g p.2)
      _ = _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
        simp only [lintegral_const, measure_univ, mul_one]
        rw [← lintegral_map (f := fun z => edist z x) (by fun_prop) measurable_fst,
          ← lintegral_map (f := fun z => edist y z) (by fun_prop) measurable_snd]
        rw [← Measure.fst, ← Measure.snd, hq.fst_eq, hq.snd_eq]
  exact ne_top_of_le_ne_top (by finiteness) hbound
end MeasureTheory

namespace MeasureTheory
/-- Cross-distance is integrable exactly when its nonnegative cost is finite. -/
theorem integrable_cross_dist_iff_lintegral_ne_top
    {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [MetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g)
    (q : Measure (X × Y)) :
    Integrable (fun p => dist (f p.1) (g p.2)) q ↔
      (∫⁻ p, edist (f p.1) (g p.2) ∂q) ≠ ∞ := by
  have hm : Continuous (fun p : X × Y => dist (f p.1) (g p.2)) :=
    (hf.continuous.comp continuous_fst).dist (hg.continuous.comp continuous_snd)
  rw [Integrable, hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => dist_nonneg)]
  simp only [hm.aestronglyMeasurable, true_and, ← edist_dist, lt_top_iff_ne_top]

/-- The real cross-distance integral equals the finite-value conversion of the
nonnegative cost; finiteness is available separately for finite-variance couplings. -/
theorem integral_cross_dist_eq_toReal
    {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [MetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g)
    (q : Measure (X × Y)) :
    (∫ p, dist (f p.1) (g p.2) ∂q) =
      (∫⁻ p, edist (f p.1) (g p.2) ∂q).toReal := by
  have hm : Continuous (fun p : X × Y => dist (f p.1) (g p.2)) :=
    (hf.continuous.comp continuous_fst).dist (hg.continuous.comp continuous_snd)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => dist_nonneg) hm.aestronglyMeasurable]
  simp only [← edist_dist]

/-- All finite-variance couplings have integrable cross-distance in every ambient. -/
theorem integrable_cross_dist_of_metricVariance_ne_top
    {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [MetricSpace Z] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {q : Measure (X × Y)} (hq : q.IsCoupling (μ : Measure X) ν)
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g)
    (hμ : metricVariance (μ : Measure X) μ ≠ ∞)
    (hν : metricVariance (ν : Measure Y) ν ≠ ∞) :
    Integrable (fun p => dist (f p.1) (g p.2)) q :=
  (integrable_cross_dist_iff_lintegral_ne_top hf hg q).mpr
    (lintegral_cross_edist_ne_top_of_metricVariance_ne_top μ ν hq hf hg hμ hν)
end MeasureTheory
