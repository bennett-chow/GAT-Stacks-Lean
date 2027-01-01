/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingMap
import RicciFlow.MeasureTheory.WassersteinOne.Primal
/-! # Transport cost under dilations
A measurable equivalence multiplying every extended distance by a nonzero factor `c` multiplies
the primal first-moment transport cost by exactly `c`, including infinite costs. Couplings are
transported in both directions by the equivalence and its inverse.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal NNReal

namespace MeasureTheory.ProbabilityMeasure

/-- A measurable equivalence multiplying all extended distances by `c ≠ 0` multiplies the primal
Wasserstein transport cost by `c`, including infinite costs. No separability is assumed. -/
theorem wassersteinOnePrimal_map_dilation {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] (e : X ≃ᵐ Y) {c : ℝ≥0} (hc : c ≠ 0)
    (he : ∀ x y, edist (e x) (e y) = c * edist x y) (μ ν : ProbabilityMeasure X) :
    wassersteinOnePrimal (μ.map e) (ν.map e) = c * wassersteinOnePrimal μ ν := by
  have hcost (q : Measure (X × X)) :
      ∫⁻ p, edist p.1 p.2 ∂q.map (Prod.map e e) = c * ∫⁻ p, edist p.1 p.2 ∂q := by
    rw [show (Prod.map e e : X × X → Y × Y) = e.prodCongr e from rfl, lintegral_map_equiv,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_congr fun p => he p.1 p.2
  apply le_antisymm
  · simp only [wassersteinOnePrimal, ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hc)
      ENNReal.coe_ne_top]
    refine le_iInf fun q => le_iInf fun hq => ?_
    rw [← hcost q]
    exact iInf_le_of_le (q.map (Prod.map e e)) (iInf_le _ (hq.map e.measurable e.measurable))
  · refine le_iInf fun q' => le_iInf fun hq' => ?_
    have hq : (q'.map (Prod.map e.symm e.symm)).IsCoupling (μ : Measure X) (ν : Measure X) := by
      have h := hq'.map e.symm.measurable e.symm.measurable
      rw [toMeasure_map, toMeasure_map, Measure.map_map e.symm.measurable e.measurable,
        Measure.map_map e.symm.measurable e.measurable] at h
      simpa using h
    have hq' : q' = (q'.map (Prod.map e.symm e.symm)).map (Prod.map e e) := by
      rw [Measure.map_map (e.measurable.prodMap e.measurable)
        (e.symm.measurable.prodMap e.symm.measurable)]
      have hid : (Prod.map e e ∘ Prod.map e.symm e.symm : Y × Y → Y × Y) = id := by
        funext p
        exact Prod.ext (e.apply_symm_apply p.1) (e.apply_symm_apply p.2)
      rw [hid, Measure.map_id]
    rw [hq', hcost]
    exact mul_le_mul_right (wassersteinOnePrimal_le_cost _ _ hq) _

end MeasureTheory.ProbabilityMeasure
