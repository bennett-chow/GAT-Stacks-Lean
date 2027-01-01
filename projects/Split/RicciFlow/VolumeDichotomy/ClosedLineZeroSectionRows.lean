/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelContinuity
import RicciFlow.VolumeDichotomy.ClosedLineFactorKernel
import RicciFlow.VolumeDichotomy.TangentProductWasserstein

/-! # The product row constructed solely from the given flow and its zero section -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- Project the actual backward probability seeded at the zero section. -/
def closedLineZeroSectionProbability (s t : I) (hst : s ≤ t) (x : X t) :
    ProbabilityMeasure (X s) :=
  (P.kernelProbability s t hst (closedLineFactorZero P X e t x)).map
    (closedLineFactorProjection P X e s)

/-- No factor metric-flow structure or joint law enters this formula. -/
def closedLineZeroSectionProductRow (s t : I) (hst : s ≤ t) (y : P.Slice t) :
    ProbabilityMeasure (P.Slice s) :=
  (tangentProductProbability
    (closedLineZeroSectionProbability P X e s t hst (closedLineFactorProjection P X e t y))
    (tangentGaussianProbability (closedLineFactorReal P X e t y)
      (2 * Real.toNNReal ((t:ℝ)-s)))).map (e s)

/-- Both the horizontal seed and the center of the Gaussian depend on the
original pole. Continuity holds before the independence of its marginals
has been proved. -/
theorem continuous_closedLineZeroSectionProductRow (s t : I) (hst : s ≤ t) :
    Continuous (closedLineZeroSectionProductRow P X e s t hst) := by
  let : SeparableSpace (X s) := closedLineFactor_separable P X e s
  have ha := (ProbabilityMeasure.continuous_map
    (closedLineFactorProjection_lipschitz P X e s).continuous).comp
      ((P.continuous_kernelProbability s t hst).comp
        ((closedLineFactorZero_isometry P X e t).continuous.comp
          (closedLineFactorProjection_lipschitz P X e t).continuous))
  have hb := (continuous_tangentGaussianProbability_center s t hst).comp
    (closedLineFactorReal_continuous P X e t)
  exact (ProbabilityMeasure.continuous_map (e s).continuous).comp
    ((ProbabilityMeasure.continuous_map (WithLp.prod_continuous_toLp 2 (X s) ℝ)).comp
      (ProbabilityMeasure.continuous_prod.comp (ha.prodMk hb)))

/-- A local product identity determines the actual first marginal, including
its dependence on the original zero-section pole. -/
theorem closedLineZeroSectionProductRow_marginal (s t : I) (hst : s ≤ t) (y : P.Slice t) :
    (closedLineZeroSectionProductRow P X e s t hst y : Measure (P.Slice s)).map
      (closedLineFactorProjection P X e s) =
      (closedLineZeroSectionProbability P X e s t hst (closedLineFactorProjection P X e t y) :
        Measure (X s)) := by
  let ν := closedLineZeroSectionProbability P X e s t hst (closedLineFactorProjection P X e t y)
  let γ := tangentGaussianProbability (closedLineFactorReal P X e t y)
    (2 * Real.toNNReal ((t:ℝ)-s))
  change (((tangentProductProbability ν γ : Measure (WithLp 2 (X s × ℝ))).map (e s)).map
    (closedLineFactorProjection P X e s)) = (ν : Measure _)
  rw [Measure.map_map (closedLineFactorProjection_lipschitz P X e s).continuous.measurable
    (e s).continuous.measurable]
  have he : closedLineFactorProjection P X e s ∘ (e s) = WithLp.fst := by
    funext v
    simp [closedLineFactorProjection]
  rw [he]
  exact congrArg ProbabilityMeasure.toMeasure (tangentProductProbability_map_fst ν γ)

/-- Independence is obtained from the joint identity at strict times.
Equal-time rows are handled directly as Dirac measures at their poles. -/
theorem closedLine_projectedIndependence_of_strict_product
    (hrows : ∀ s t (hst : s < t) (y : P.Slice t),
      closedLineZeroSectionProductRow P X e s t hst.le y = P.kernelProbability s t hst.le y) :
    ClosedLineFactorProjectedIndependence P X e := by
  intro s t hst x z
  rcases lt_or_eq_of_le hst with h|rfl
  · let y := e t (WithLp.toLp 2 (x,z))
    have H := closedLineZeroSectionProductRow_marginal P X e s t h.le y
    rw [hrows s t h y] at H
    simpa only [y,closedLineFactorProjection,IsometryEquiv.symm_apply_apply,
      closedLineZeroSectionProbability, ProbabilityMeasure.toMeasure_map, kernelProbability,
      Measure.coe_toProbabilityMeasure] using H
  · rw [P.kernel_refl,Kernel.id_apply,Kernel.id_apply,
      Measure.map_dirac' (closedLineFactorProjection_lipschitz P X e s).continuous.measurable,
      Measure.map_dirac' (closedLineFactorProjection_lipschitz P X e s).continuous.measurable,
      closedLineFactorProjection_zero]
    simp [closedLineFactorProjection]

end RicciFlow.VolumeDichotomy
