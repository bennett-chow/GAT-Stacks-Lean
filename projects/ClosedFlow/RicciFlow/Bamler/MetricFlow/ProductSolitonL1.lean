/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductFlowL1Concentration
import RicciFlow.Bamler.MetricFlow.SolitonVariance

/-!
# Products of metric solitons (journal Proposition 3.45, `ℓ¹` product)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.45 (p. 1159); arXiv 2008.09298v2, the proposition after
`Prop_metric_soliton_properties`. Printed statement: if `(𝒳ⁱ, (μⁱ_t))`, `i = 1, 2`, are metric
solitons and `𝒳¹²` is their Cartesian product, then `(𝒳¹², (μ¹_t ⊗ μ²_t))` is a metric soliton.

The printed product uses the Euclidean distance, and then `𝒳¹²` need not be a metric flow
(`ProductGaussianCounterexample.lean`). This file proves the statement for the `ℓ¹` product
`productL1`, which is a metric flow (`ProductFlowL1.lean`). The proof takes:
- **model space** `WithLp 1 (X¹ × X²)`;
- **slice isometries** `φ_t = φ¹_t × φ²_t` (`SolitonModel.productL1Slice`). Since
  `√|t| d¹ + √|t| d² = √|t| (d¹ + d²)`, the soliton rescaling commutes with the `ℓ¹` sum;
- **potential** `μ¹ ⊗ μ²`;
- **model measures** `ν'¹_{y₁;σ} ⊗ ν'²_{y₂;σ}`.

The model spaces are second countable because they are homeomorphic to slices
(`SolitonModel.secondCountableTopology`). The headline is `IsMetricSoliton.productL1`.

Concentration enters only through journal Proposition 3.43 (variance bound, reverse direction),
not through Proposition 3.45. For an `ℓ¹` product of `H₁`- and `H₂`-concentrated solitons,
`IsMetricSoliton.metricVariance_productL1_le` gives `Var(μ¹_t ⊗ μ²_t) ≤ (√(H₁|t|) + √(H₂|t|))²`.
This holds even though the product flow need not be `(H₁ + H₂)`-concentrated
(`ProductCounterexample.not_isHConcentrated_productL1`).
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ}

namespace SolitonModel

variable {hI : IsSolitonTimes I} {F G : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
  {ν : G.ConjugateHeatFlow}

/-- The model space of a metric soliton is second countable: it is homeomorphic to a slice. -/
theorem secondCountableTopology {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI F μ X) : SecondCountableTopology X := by
  obtain ⟨t, ht⟩ := hI.nonempty
  have : NeZero (solitonScale t) := ⟨(solitonScale_pos (hI.neg ht)).ne'⟩
  exact ((ScaledMetric.homeomorph (solitonScale t) X).trans
    (S.slice ⟨t, ht⟩).toHomeomorph.symm).secondCountableTopology

variable {X₁ X₂ : Type u} [MetricSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
  [MetricSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
  (S₁ : SolitonModel hI F μ X₁) (S₂ : SolitonModel hI G ν X₂)

/-- The product slice map `φ¹_t × φ²_t` into the `ℓ¹` model space. -/
def productL1Phi (t : I) (x : ProductSliceL1 F G t) : WithLp 1 (X₁ × X₂) :=
  WithLp.toLp 1 (S₁.phi t x.fst, S₂.phi t x.snd)

/-- The product slice isometry `φ¹_t × φ²_t : 𝒳¹_t ×₁ 𝒳²_t ≃ (X¹ ×₁ X², √|t| d)`: the soliton
rescaling commutes with the `ℓ¹` sum. -/
def productL1Slice (t : I) :
    ProductSliceL1 F G t ≃ᵢ ScaledMetric (solitonScale t) (WithLp 1 (X₁ × X₂)) where
  toFun x := ScaledMetric.mk (productL1Phi S₁ S₂ t x)
  invFun y := WithLp.toLp 1 (S₁.phiInv t y.val.fst, S₂.phiInv t y.val.snd)
  left_inv x := by
    change WithLp.toLp 1 (S₁.phiInv t (S₁.phi t x.fst), S₂.phiInv t (S₂.phi t x.snd)) = x
    rw [phiInv_phi, phiInv_phi]
    rfl
  right_inv y := by
    apply ScaledMetric.ext
    change WithLp.toLp 1 (S₁.phi t (S₁.phiInv t y.val.fst), S₂.phi t (S₂.phiInv t y.val.snd)) =
      y.val
    rw [phi_phiInv, phi_phiInv]
    rfl
  isometry_toFun := by
    intro x y
    change (solitonScale t : ℝ≥0∞) * edist (productL1Phi S₁ S₂ t x) (productL1Phi S₁ S₂ t y) =
      edist x y
    have h₁ : edist x.fst y.fst = solitonScale t * edist (S₁.phi t x.fst) (S₁.phi t y.fst) :=
      ((S₁.slice t).edist_eq x.fst y.fst).symm
    have h₂ : edist x.snd y.snd = solitonScale t * edist (S₂.phi t x.snd) (S₂.phi t y.snd) :=
      ((S₂.slice t).edist_eq x.snd y.snd).symm
    rw [WithLp.edist_prod_one, WithLp.edist_prod_one x y, h₁, h₂, mul_add]
    rfl

/-- The product slice map is measurable. -/
theorem measurable_productL1Phi (t : I) : Measurable (productL1Phi S₁ S₂ t) :=
  (MeasurableEquiv.toLp 1 (X₁ × X₂)).measurable.comp
    (((S₁.measurable_phi t).prodMap (S₂.measurable_phi t)).comp
      (MeasurableEquiv.toLp 1 (F.Slice t × G.Slice t)).symm.measurable)

/-- Pushing a transported product measure along `φ¹ × φ²` gives the transported product of the
pushforwards. -/
theorem map_productL1Phi_map_prod (t : I) (m₁ : Measure (F.Slice t)) (m₂ : Measure (G.Slice t))
    [SFinite m₁] [SFinite m₂] :
    ((m₁.prod m₂).map (MeasurableEquiv.toLp 1 (F.Slice t × G.Slice t))).map
        (productL1Phi S₁ S₂ t) =
      ((m₁.map (S₁.phi t)).prod (m₂.map (S₂.phi t))).map (MeasurableEquiv.toLp 1 (X₁ × X₂)) := by
  rw [Measure.map_map (measurable_productL1Phi S₁ S₂ t) (MeasurableEquiv.measurable _),
    Measure.map_prod_map _ _ (S₁.measurable_phi t) (S₂.measurable_phi t),
    Measure.map_map (MeasurableEquiv.measurable _)
      ((S₁.measurable_phi t).prodMap (S₂.measurable_phi t))]
  rfl

variable [SecondCountableTopologyEither X₁ X₂]

/-- **The `ℓ¹` product of two metric soliton models** (journal Proposition 3.45 for the `ℓ¹`
product). -/
def productL1 : SolitonModel hI (MetricFlow.productL1 F G) (μ.productL1 ν) (WithLp 1 (X₁ × X₂))
    where
  slice t := productL1Slice S₁ S₂ t
  potential := productProbabilityL1 S₁.potential S₂.potential
  map_probability t := by
    have h : (((μ.probability t : Measure (F.Slice t)).prod
        (ν.probability t : Measure (G.Slice t))).map
          (MeasurableEquiv.toLp 1 (F.Slice t × G.Slice t))).map (productL1Phi S₁ S₂ t) =
        ((S₁.potential : Measure X₁).prod (S₂.potential : Measure X₂)).map
          (MeasurableEquiv.toLp 1 (X₁ × X₂)) := by
      rw [map_productL1Phi_map_prod, S₁.map_phi_probability, S₂.map_phi_probability]
    exact h
  measure σ hσ y := productProbabilityL1 (S₁.measure σ hσ y.fst) (S₂.measure σ hσ y.snd)
  map_kernel s t hst x := by
    have h : ∀ x' : ProductSliceL1 F G t,
        (productKernelL1 F G s t hst x').map (productL1Phi S₁ S₂ s) =
          ((S₁.measure (Real.log ((s : ℝ) / t)) (Real.log_div_nonneg_of_le_of_neg hst
              (hI.neg t.2)) (S₁.phi t x'.fst) : Measure X₁).prod
            (S₂.measure (Real.log ((s : ℝ) / t)) (Real.log_div_nonneg_of_le_of_neg hst
              (hI.neg t.2)) (S₂.phi t x'.snd) : Measure X₂)).map
            (MeasurableEquiv.toLp 1 (X₁ × X₂)) := by
      intro x'
      rw [productKernelL1_apply, map_productL1Phi_map_prod, S₁.map_phi_kernel,
        S₂.map_phi_kernel]
    exact h x

/-- The slice maps of the product model are `φ¹_t × φ²_t`. -/
theorem productL1_phi (t : I) (x : ProductSliceL1 F G t) :
    (productL1 S₁ S₂).phi t x = WithLp.toLp 1 (S₁.phi t x.fst, S₂.phi t x.snd) := rfl

/-- The potential of the product model is the product of the potentials. -/
theorem productL1_potential :
    ((productL1 S₁ S₂).potential : Measure (WithLp 1 (X₁ × X₂))) =
      ((S₁.potential : Measure X₁).prod (S₂.potential : Measure X₂)).map
        (MeasurableEquiv.toLp 1 (X₁ × X₂)) := rfl

/-- The model measures of the product model are the products of the model measures. -/
theorem productL1_measure (σ : ℝ) (hσ : 0 ≤ σ) (y : WithLp 1 (X₁ × X₂)) :
    ((productL1 S₁ S₂).measure σ hσ y : Measure (WithLp 1 (X₁ × X₂))) =
      ((S₁.measure σ hσ y.fst : Measure X₁).prod (S₂.measure σ hσ y.snd : Measure X₂)).map
        (MeasurableEquiv.toLp 1 (X₁ × X₂)) := rfl

end SolitonModel

/-- **Journal Proposition 3.45 for the `ℓ¹` product.** If `(𝒳¹, (μ¹_t))` and `(𝒳², (μ²_t))` are
metric solitons over the same time set, then so is `(𝒳¹ ×₁ 𝒳², (μ¹_t ⊗ μ²_t))`. -/
theorem IsMetricSoliton.productL1 {F G : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    {ν : G.ConjugateHeatFlow} (hF : IsMetricSoliton F μ) (hG : IsMetricSoliton G ν) :
    IsMetricSoliton (MetricFlow.productL1 F G) (μ.productL1 ν) := by
  obtain ⟨hI, X₁, _, _, _, ⟨S₁⟩⟩ := hF
  obtain ⟨_, X₂, _, _, _, ⟨S₂⟩⟩ := hG
  have := S₁.secondCountableTopology
  have := S₂.secondCountableTopology
  exact ⟨hI, WithLp 1 (X₁ × X₂), inferInstance, inferInstance, inferInstance,
    ⟨S₁.productL1 S₂⟩⟩

/-- **The variance bound for `ℓ¹` products of solitons.** If `(𝒳ⁱ, (μⁱ_t))` are metric solitons
and `𝒳ⁱ` is `Hᵢ`-concentrated, then the product potential satisfies
`Var(μ¹_t ⊗ μ²_t) ≤ (√(H₁|t|) + √(H₂|t|))²`, although the product flow need not be
`(H₁ + H₂)`-concentrated. -/
theorem IsMetricSoliton.metricVariance_productL1_le {F G : MetricFlow.{u} I}
    {μ : F.ConjugateHeatFlow} {ν : G.ConjugateHeatFlow} (hF : IsMetricSoliton F μ)
    (hG : IsMetricSoliton G ν) {H₁ H₂ : ℝ≥0} (h₁ : F.IsHConcentrated H₁)
    (h₂ : G.IsHConcentrated H₂) (t : I) :
    metricVariance ((μ.productL1 ν).probability t : Measure ((MetricFlow.productL1 F G).Slice t))
        ((μ.productL1 ν).probability t) ≤
      (ENNReal.ofReal (H₁ * |(t : ℝ)|) ^ (1 / (2 : ℝ)) +
        ENNReal.ofReal (H₂ * |(t : ℝ)|) ^ (1 / (2 : ℝ))) ^ 2 := by
  have hV₁ := hF.metricVariance_le h₁ t
  have hV₂ := hG.metricVariance_le h₂ t
  have hM₁ := (metricMeanDistance_le_sqrt_metricVariance (μ.probability t : Measure (F.Slice t))
    (μ.probability t)).trans (ENNReal.rpow_le_rpow hV₁ (by norm_num))
  have hM₂ := (metricMeanDistance_le_sqrt_metricVariance (ν.probability t : Measure (G.Slice t))
    (ν.probability t)).trans (ENNReal.rpow_le_rpow hV₂ (by norm_num))
  have hsq (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have key : metricVariance (((μ.probability t : Measure (F.Slice t)).prod
        (ν.probability t : Measure (G.Slice t))).map
          (MeasurableEquiv.toLp 1 (F.Slice t × G.Slice t)))
      (((μ.probability t : Measure (F.Slice t)).prod
        (ν.probability t : Measure (G.Slice t))).map
          (MeasurableEquiv.toLp 1 (F.Slice t × G.Slice t))) ≤
      (ENNReal.ofReal (H₁ * |(t : ℝ)|) ^ (1 / (2 : ℝ)) +
        ENNReal.ofReal (H₂ * |(t : ℝ)|) ^ (1 / (2 : ℝ))) ^ 2 := by
    rw [metricVariance_prod_withLp_one]
    calc _ ≤ ENNReal.ofReal (H₁ * |(t : ℝ)|) + ENNReal.ofReal (H₂ * |(t : ℝ)|) +
          2 * (ENNReal.ofReal (H₁ * |(t : ℝ)|) ^ (1 / (2 : ℝ)) *
            ENNReal.ofReal (H₂ * |(t : ℝ)|) ^ (1 / (2 : ℝ))) := by
          gcongr
      _ = _ := by
          rw [add_sq, hsq, hsq]
          ring
  exact key

end Bamler.MetricFlow
