/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingGraph
import RicciFlow.MeasureTheory.Measure.CouplingMap
import RicciFlow.MeasureTheory.WassersteinOne.Primal

/-!
# Transport under measurable and Lipschitz maps

Graph couplings bound displacement costs. Pushforwards of arbitrary couplings
give the Lipschitz contraction estimate, without strong duality.
-/

open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- Moving each point through a measurable map bounds transport by the
average displacement. -/
theorem wassersteinOnePrimal_map_self_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) {f : X → X} (hf : Measurable f) :
    wassersteinOnePrimal μ (μ.map f) ≤ ∫⁻ x, edist x (f x) ∂(μ : Measure X) := by
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂(μ : Measure X).map (fun x => (x, f x)) :=
      wassersteinOnePrimal_le_cost _ _ (Measure.isCoupling_graph (μ : Measure X) hf)
    _ = _ := lintegral_map measurable_edist (measurable_id.prodMk hf)

/-- Pushing both probabilities through an `L`-Lipschitz map multiplies their
transport distance by at most `L`, including `L = 0` and infinite distances. -/
theorem wassersteinOnePrimal_map_le
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : ProbabilityMeasure X) {f : X → Y} {L : NNReal} (hL : LipschitzWith L f) :
    wassersteinOnePrimal (μ.map f) (ν.map f) ≤ L * wassersteinOnePrimal μ ν := by
  have hf : Measurable f := hL.continuous.measurable
  have hcost (q : Measure (X × X)) (hq : q.IsCoupling (μ : Measure X) (ν : Measure X)) :
      wassersteinOnePrimal (μ.map f) (ν.map f) ≤
        (L : ℝ≥0∞) * ∫⁻ p, edist p.1 p.2 ∂q := by
    calc
      _ ≤ ∫⁻ p, edist p.1 p.2 ∂q.map (Prod.map f f) :=
        wassersteinOnePrimal_le_cost (μ.map f) (ν.map f) (hq.map hf hf)
      _ = ∫⁻ p, edist (f p.1) (f p.2) ∂q := lintegral_map measurable_edist (hf.prodMap hf)
      _ ≤ ∫⁻ p, (L : ℝ≥0∞) * edist p.1 p.2 ∂q :=
        lintegral_mono fun p => hL p.1 p.2
      _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
  by_cases hzero : L = 0
  · simpa only [hzero, ENNReal.coe_zero, zero_mul] using
      hcost ((μ : Measure X).prod (ν : Measure X)) (Measure.isCoupling_prod _ _)
  · simp only [wassersteinOnePrimal,
      ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hzero) ENNReal.coe_ne_top]
    exact le_iInf fun q => le_iInf fun hq => hcost q hq

end MeasureTheory.ProbabilityMeasure
