/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingGraph
import RicciFlow.MeasureTheory.Measure.CouplingMap
import RicciFlow.MeasureTheory.WassersteinP.Primal

/-!
# `p`-transport under measurable and Lipschitz maps

The graph coupling bounds the `p`-transport distance between a probability
measure and its image by the `p`-th root of the average `p`-th power
displacement. Pushing couplings forward gives the Lipschitz contraction
estimate. Neither statement assumes finite moments or strong duality.
-/

open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- Moving each point through a measurable map bounds the `p`-transport distance
by the `p`-th root of the average `p`-th power displacement. -/
theorem wassersteinPrimal_map_self_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 ≤ p) (μ : ProbabilityMeasure X) {f : X → X}
    (hf : Measurable f) :
    wassersteinPrimal p μ (μ.map f) ≤ (∫⁻ x, edist x (f x) ^ p ∂(μ : Measure X)) ^ (1 / p) := by
  calc
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(μ : Measure X).map (fun x => (x, f x))) ^ (1 / p) :=
      wassersteinPrimal_le_cost hp _ _ (Measure.isCoupling_graph (μ : Measure X) hf)
    _ = _ := by rw [lintegral_map (measurable_edist.pow_const p) (measurable_id'.prodMk hf)]

/-- Moving each point of a measure by two measurable maps bounds the
`p`-transport distance between the two images by the `p`-th root of the average
`p`-th power distance between the moved points. -/
theorem wassersteinPrimal_map_map_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 ≤ p) (μ : ProbabilityMeasure X) {f g : X → X}
    (hf : Measurable f) (hg : Measurable g) :
    wassersteinPrimal p (μ.map f) (μ.map g) ≤
      (∫⁻ x, edist (f x) (g x) ^ p ∂(μ : Measure X)) ^ (1 / p) := by
  have hc : ((μ : Measure X).map (fun x => (f x, g x))).IsCoupling
      (μ.map f : Measure X) (μ.map g : Measure X) :=
    ⟨Measure.fst_map_prodMk hf hg, Measure.snd_map_prodMk hf hg⟩
  calc
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(μ : Measure X).map (fun x => (f x, g x))) ^ (1 / p) :=
      wassersteinPrimal_le_cost hp _ _ hc
    _ = _ := by rw [lintegral_map (measurable_edist.pow_const p) (hf.prodMk hg)]

/-- Pushing both probabilities through an `L`-Lipschitz map multiplies their
`p`-transport distance by at most `L`, for every positive real exponent,
including `L = 0` and infinite distances. -/
theorem wassersteinPrimal_map_le
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {p : ℝ} (hp : 0 < p) (μ ν : ProbabilityMeasure X) {f : X → Y} {L : NNReal}
    (hL : LipschitzWith L f) :
    wassersteinPrimal p (μ.map f) (ν.map f) ≤ L * wassersteinPrimal p μ ν := by
  have hf : Measurable f := hL.continuous.measurable
  have hcost (q : Measure (X × X)) (hq : q.IsCoupling (μ : Measure X) (ν : Measure X)) :
      wassersteinPrimal p (μ.map f) (ν.map f) ≤
        (L : ℝ≥0∞) * (∫⁻ z, edist z.1 z.2 ^ p ∂q) ^ (1 / p) := by
    calc
      _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂q.map (Prod.map f f)) ^ (1 / p) :=
        wassersteinPrimal_le_cost hp.le (μ.map f) (ν.map f) (hq.map hf hf)
      _ = (∫⁻ z, edist (f z.1) (f z.2) ^ p ∂q) ^ (1 / p) := by
        rw [lintegral_map (measurable_edist.pow_const p) (hf.prodMap hf)]
        rfl
      _ ≤ (∫⁻ z, (L : ℝ≥0∞) ^ p * edist z.1 z.2 ^ p ∂q) ^ (1 / p) := by
        gcongr with z
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        exact ENNReal.rpow_le_rpow (hL z.1 z.2) hp.le
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), one_div,
          ENNReal.rpow_rpow_inv hp.ne']
  by_cases hzero : L = 0
  · simpa only [hzero, ENNReal.coe_zero, zero_mul] using
      hcost ((μ : Measure X).prod (ν : Measure X)) (Measure.isCoupling_prod _ _)
  · rw [wassersteinPrimal_eq_iInf hp μ ν]
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hzero) ENNReal.coe_ne_top]
    exact le_iInf fun q => le_iInf fun hq => hcost q hq

end MeasureTheory.ProbabilityMeasure
