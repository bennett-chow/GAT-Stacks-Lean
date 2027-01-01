/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Primal
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! The genuine diagonal coupling for a fixed probability factor in the L²
metric product. Couplings and primal transport are as in MSM293,
`tex/Chapter-06.tex`, §6.1.4, the coupling remark following
`eq: Wasserstein dist bounds int f dmus`. No metric-flow product is asserted. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

section Measures
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The actual product probability on the L² metric-product carrier. -/
def tangentProductProbability (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Z) :
    ProbabilityMeasure (WithLp 2 (X × Z)) :=
  ProbabilityMeasure.map
    (⟨(μ : Measure X).prod (η : Measure Z), inferInstance⟩ : ProbabilityMeasure (X × Z))
    (WithLp.toLp 2)

@[simp] theorem tangentProductProbability_toMeasure
    (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Z) :
    (tangentProductProbability μ η : Measure (WithLp 2 (X × Z))) =
      ((μ : Measure X).prod (η : Measure Z)).map (WithLp.toLp 2) := rfl

/-- Both coupled points receive exactly the same auxiliary coordinate. -/
def tangentDiagonalProductCoupling (q : Measure (X × Y)) (η : ProbabilityMeasure Z) :
    Measure (WithLp 2 (X × Z) × WithLp 2 (Y × Z)) :=
  (q.prod (η : Measure Z)).map
    (fun p => (WithLp.toLp 2 (p.1.1, p.2), WithLp.toLp 2 (p.1.2, p.2)))

/-- Exact marginal identities for the same-coordinate product coupling. -/
theorem tangentDiagonalProductCoupling_isCoupling
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (η : ProbabilityMeasure Z)
    {q : Measure (X × Y)} (hq : q.IsCoupling (μ : Measure X) (ν : Measure Y)) :
    (tangentDiagonalProductCoupling q η).IsCoupling
      (tangentProductProbability μ η : Measure (WithLp 2 (X × Z)))
      (tangentProductProbability ν η : Measure (WithLp 2 (Y × Z))) := by
  let _ : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hl : Measurable (fun p : (X × Y) × Z => WithLp.toLp 2 (p.1.1, p.2)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_fst.fst.prodMk measurable_snd)
  have hr : Measurable (fun p : (X × Y) × Z => WithLp.toLp 2 (p.1.2, p.2)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_fst.snd.prodMk measurable_snd)
  constructor
  · rw [tangentDiagonalProductCoupling, Measure.fst_map_prodMk hl hr]
    change (q.prod (η : Measure Z)).map
      ((WithLp.toLp 2) ∘ Prod.map Prod.fst id) = _
    rw [← Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_fst.prodMap measurable_id),
      ← Measure.map_prod_map q (η : Measure Z) measurable_fst measurable_id, Measure.map_id]
    change (q.fst.prod (η : Measure Z)).map (WithLp.toLp 2) = _
    rw [hq.fst_eq]
    rfl
  · rw [tangentDiagonalProductCoupling, Measure.snd_map_prodMk hl hr]
    change (q.prod (η : Measure Z)).map
      ((WithLp.toLp 2) ∘ Prod.map Prod.snd id) = _
    rw [← Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map q (η : Measure Z) measurable_snd measurable_id, Measure.map_id]
    change (q.snd.prod (η : Measure Z)).map (WithLp.toLp 2) = _
    rw [hq.snd_eq]
    rfl

end Measures

section Cost
variable {X Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Z]

/-- A shared coordinate contributes zero to the genuine L² product distance. -/
theorem tangentProduct_edist_same_second (x y : X) (z : Z) :
    edist (WithLp.toLp 2 (x, z)) (WithLp.toLp 2 (y, z)) = edist x y := by
  rw [WithLp.prod_edist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [WithLp.fst, WithLp.snd, edist_self,
    ENNReal.toReal_ofNat, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), add_zero]
  rw [← ENNReal.rpow_mul]
  norm_num

end Cost

section IntegralCost
variable {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
  [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]
  [SecondCountableTopology X] [SecondCountableTopology Z]

/-- Exact equality of the lifted cost, including infinite costs. No first-moment
hypothesis on the common factor is needed because its coordinates coincide. -/
theorem lintegral_edist_tangentDiagonalProductCoupling
    (q : Measure (X × X)) [SFinite q] (η : ProbabilityMeasure Z) :
    (∫⁻ p, edist p.1 p.2 ∂tangentDiagonalProductCoupling q η) =
      ∫⁻ p, edist p.1 p.2 ∂q := by
  have hm : Measurable (fun p : (X × X) × Z =>
      (WithLp.toLp 2 (p.1.1, p.2), WithLp.toLp 2 (p.1.2, p.2))) := by fun_prop
  rw [tangentDiagonalProductCoupling, lintegral_map measurable_edist hm]
  simp_rw [tangentProduct_edist_same_second]
  rw [lintegral_prod _ (measurable_fst.fst.edist measurable_fst.snd).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

end IntegralCost
end RicciFlow.VolumeDichotomy
