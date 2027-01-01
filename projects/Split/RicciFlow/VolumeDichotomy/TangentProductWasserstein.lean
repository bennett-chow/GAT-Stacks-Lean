/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentProductCoupling
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import RicciFlow.MeasureTheory.GromovWassersteinOne.Basic

/-! Tensoring native primal and Gromov--Wasserstein comparisons by a fixed
probability factor in the genuine L² product. All statements are static. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

section Maps
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Product probabilities commute with the actual map on the first factor. -/
theorem tangentProductProbability_map
    (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Z) {f : X → Y} (hf : Measurable f) :
    ProbabilityMeasure.map (tangentProductProbability μ η) (WithLp.map 2 (Prod.map f id)) =
      tangentProductProbability (ProbabilityMeasure.map μ f) η := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, tangentProductProbability_toMeasure]
  have hm : Measurable (WithLp.map 2 (Prod.map f id)) :=
    (WithLp.measurable_toLp 2 (Y × Z)).comp ((hf.prodMap measurable_id).comp
      (WithLp.measurable_ofLp 2 (X × Z)))
  rw [Measure.map_map hm (WithLp.measurable_toLp 2 _)]
  change ((μ : Measure X).prod (η : Measure Z)).map
    ((WithLp.toLp 2) ∘ Prod.map f id) = _
  rw [← Measure.map_map (WithLp.measurable_toLp 2 _) (hf.prodMap measurable_id),
    ← Measure.map_prod_map (μ : Measure X) (η : Measure Z) hf measurable_id, Measure.map_id]

/-- Exact first marginal on the L² product carrier. -/
@[simp] theorem tangentProductProbability_map_fst
    (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Z) :
    ProbabilityMeasure.map (tangentProductProbability μ η) WithLp.fst = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, tangentProductProbability_toMeasure]
  have hf : Measurable (WithLp.fst : WithLp 2 (X × Z) → X) :=
    measurable_fst.comp (WithLp.measurable_ofLp 2 (X × Z))
  rw [Measure.map_map hf (WithLp.measurable_toLp 2 (X × Z))]
  change ((μ : Measure X).prod (η : Measure Z)).fst = (μ : Measure X)
  exact Measure.fst_prod

end Maps

section Primal
variable {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
  [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]
  [SecondCountableTopology X] [SecondCountableTopology Z]

/-- Tensoring by the same probability preserves the extended primal W₁
exactly. No first moment is assumed or needed for this equality. -/
theorem wassersteinOnePrimal_tangentProduct_eq
    (μ ν : ProbabilityMeasure X) (η : ProbabilityMeasure Z) :
    ProbabilityMeasure.wassersteinOnePrimal (tangentProductProbability μ η)
      (tangentProductProbability ν η) = ProbabilityMeasure.wassersteinOnePrimal μ ν := by
  apply le_antisymm
  · change _ ≤ ⨅ (q : Measure (X × X))
      (_ : q.IsCoupling (μ : Measure X) (ν : Measure X)), ∫⁻ p, edist p.1 p.2 ∂q
    apply le_iInf
    intro q
    apply le_iInf
    intro hq
    let _ : IsProbabilityMeasure q := hq.isProbabilityMeasure
    exact (ProbabilityMeasure.wassersteinOnePrimal_le_cost _ _
      (tangentDiagonalProductCoupling_isCoupling μ ν η hq)).trans_eq
      (lintegral_edist_tangentDiagonalProductCoupling q η)
  · have hf : LipschitzWith 1 (WithLp.fst : WithLp 2 (X × Z) → X) := by
      intro a b
      simpa only [ENNReal.coe_one, one_mul] using WithLp.edist_fst_le a b
    simpa only [tangentProductProbability_map_fst, ENNReal.coe_one, one_mul] using
      ProbabilityMeasure.wassersteinOnePrimal_map_le
        (tangentProductProbability μ η) (tangentProductProbability ν η) hf

end Primal

universe u v
section Embeddings
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]
  {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Extend an actual native comparison embedding by the identity of the fixed
factor, using the L² product in both sources and the common ambient space. -/
def tangentProductCommonEmbedding (e : Metric.CommonEmbedding X Y) (Z : Type v)
    [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    Metric.CommonEmbedding (WithLp 2 (X × Z)) (WithLp 2 (Y × Z)) where
  Space := WithLp 2 (e.Space × Z)
  metric := inferInstance
  complete := inferInstance
  separable := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  left := WithLp.map 2 (Prod.map e.left id)
  right := WithLp.map 2 (Prod.map e.right id)
  isometry_left := e.isometry_left.withLpProdMap (p := 2) isometry_id
  isometry_right := e.isometry_right.withLpProdMap (p := 2) isometry_id

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- The extended comparison has exactly the original ambient transport cost. -/
theorem tangentProductCommonEmbedding_cost
    (e : Metric.CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (η : ProbabilityMeasure Z) :
    (tangentProductCommonEmbedding e Z).cost
      (tangentProductProbability μ η) (tangentProductProbability ν η) = e.cost μ ν := by
  change ProbabilityMeasure.wassersteinOnePrimal
    (ProbabilityMeasure.map (tangentProductProbability μ η)
      (WithLp.map 2 (Prod.map e.left id)))
    (ProbabilityMeasure.map (tangentProductProbability ν η)
      (WithLp.map 2 (Prod.map e.right id))) = _
  rw [tangentProductProbability_map μ η e.isometry_left.continuous.measurable,
    tangentProductProbability_map ν η e.isometry_right.continuous.measurable,
    wassersteinOnePrimal_tangentProduct_eq]
  rfl

/-- Tensoring by one fixed probability cannot increase native Gromov--W₁. -/
theorem gromovWassersteinOne_tangentProduct_le
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (η : ProbabilityMeasure Z) :
    ProbabilityMeasure.gromovWassersteinOne (tangentProductProbability μ η)
      (tangentProductProbability ν η) ≤ ProbabilityMeasure.gromovWassersteinOne μ ν := by
  change _ ≤ ⨅ e : Metric.CommonEmbedding X Y, e.cost μ ν
  apply le_iInf
  intro e
  exact (ProbabilityMeasure.gromovWassersteinOne_le_cost _ _
    (tangentProductCommonEmbedding e Z)).trans_eq (tangentProductCommonEmbedding_cost e μ ν η)

end Embeddings

/-- A genuinely changing-space Gromov--W₁ limit retains any fixed probability
factor. The spaces may vary with the sequence index. -/
theorem tendsto_gromovWassersteinOne_tangentProduct
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) (η : ProbabilityMeasure Z)
    (h : Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne (μ n) ν) atTop (𝓝 0)) :
    Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne
      (tangentProductProbability (μ n) η) (tangentProductProbability ν η)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => gromovWassersteinOne_tangentProduct_le (μ n) ν η)

end RicciFlow.VolumeDichotomy
