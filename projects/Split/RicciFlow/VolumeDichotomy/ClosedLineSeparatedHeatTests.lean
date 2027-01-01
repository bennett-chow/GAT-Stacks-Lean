/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineZeroSectionRows
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Determining the joint law by bounded product heat tests

In Bamler III v2, the final step of the proof of Theorem 15.50 identifies
the two heat evolutions on the regular locus. Here only products of bounded
continuous initial data on the horizontal factor and the real line are
needed to identify the complete backward probability.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal BoundedContinuousFunction
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- For a single transition the actual zero-section seed and centered
Gaussian determine its full law when their bounded continuous product
tests reproduce the observed joint expectations. -/
theorem closedLineZeroSectionProductRow_eq_of_separated_heat
    (s t : I) (hst : s ≤ t) (y : P.Slice t)
    (hheat : ∀ (a : X s →ᵇ ℝ) (b : ℝ →ᵇ ℝ),
      (∫ w, a (closedLineFactorProjection P X e s w) * b (closedLineFactorReal P X e s w)
        ∂P.kernel s t hst y) =
        (∫ x, a x ∂(closedLineZeroSectionProbability P X e s t hst
          (closedLineFactorProjection P X e t y) : Measure (X s))) *
        (∫ z, b z ∂gaussianReal (closedLineFactorReal P X e t y)
          (2 * Real.toNNReal ((t : ℝ) - s)))) :
    closedLineZeroSectionProductRow P X e s t hst y = P.kernelProbability s t hst y := by
  let π : P.Slice s → X s × ℝ := fun w => ((e s).symm w).ofLp
  let j : X s × ℝ → P.Slice s := fun v => e s (WithLp.toLp 2 v)
  have hπ : Measurable π := (WithLp.measurable_ofLp 2 _).comp (e s).symm.continuous.measurable
  have hj : Measurable j := (e s).continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  let γ := gaussianReal (closedLineFactorReal P X e t y) (2 * Real.toNNReal ((t:ℝ)-s))
  let ν := closedLineZeroSectionProbability P X e s t hst (closedLineFactorProjection P X e t y)
  let ξ := P.kernel s t hst y
  have hprod : ξ.map π = (ν : Measure (X s)).prod γ := by
    apply Measure.eq_prod_of_integral_mul_boundedContinuousFunction
    intro a b
    have hi : AEStronglyMeasurable (fun p : X s × ℝ => a p.1 * b p.2) (ξ.map π) :=
      ((a.continuous.measurable.comp measurable_fst).mul
        (b.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    rw [integral_map hπ.aemeasurable hi]
    exact hheat a b
  have hinv : j ∘ π = id := funext fun w => (e s).apply_symm_apply w
  apply ProbabilityMeasure.toMeasure_injective
  change (((ν : Measure (X s)).prod γ).map (WithLp.toLp 2)).map (e s) = ξ
  rw [Measure.map_map (e s).continuous.measurable (WithLp.measurable_toLp 2 _)]
  change ((ν : Measure (X s)).prod γ).map j = _
  rw [← hprod,Measure.map_map hj hπ,hinv,Measure.map_id]

end RicciFlow.VolumeDichotomy
