/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineJointFourier
import RicciFlow.VolumeDichotomy.ClosedLineSeparatedHeatTests

/-! # Recovering the closed-limit transition law from caloric line modes -/
noncomputable section
open MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow
open scoped BoundedContinuousFunction Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- The characteristic tests involve the actual horizontal seed at height zero
and the Gaussian of variance twice the elapsed time. They determine the entire
backward law at the given pole. -/
theorem closedLine_productRow_eq_of_mixed_gaussian_modes
    (s t : I) (hst : s ≤ t) (y : P.Slice t)
    (hmode : ∀ (a : X s →ᵇ ℝ) (k θ : ℝ),
      (∫ w, a (closedLineFactorProjection P X e s w) *
          Real.cos (k * closedLineFactorReal P X e s w - θ) ∂P.kernel s t hst y) =
        (∫ x, a x ∂(closedLineZeroSectionProbability P X e s t hst
          (closedLineFactorProjection P X e t y) : Measure (X s))) *
          (∫ z, Real.cos (k * z - θ) ∂gaussianReal (closedLineFactorReal P X e t y)
            (2 * Real.toNNReal ((t : ℝ) - s)))) :
    closedLineZeroSectionProductRow P X e s t hst y = P.kernelProbability s t hst y := by
  let π := fun w : P.Slice s => ((e s).symm w).ofLp
  have hπ : Measurable π := (WithLp.measurable_ofLp 2 _).comp (e s).symm.continuous.measurable
  let ξ := P.kernel s t hst y
  let γ := gaussianReal (closedLineFactorReal P X e t y) (2 * Real.toNNReal ((t : ℝ) - s))
  let ν := closedLineZeroSectionProbability P X e s t hst (closedLineFactorProjection P X e t y)
  have hprod : ξ.map π = (ν : Measure (X s)).prod γ := by
    apply closedLine_joint_measure_eq_of_mixed_cosines
    intro a k θ
    have hi : AEStronglyMeasurable (fun p : X s × ℝ => a p.1 * Real.cos (k * p.2 - θ))
        (ξ.map π) := by
      apply Measurable.aestronglyMeasurable
      exact (a.continuous.measurable.comp measurable_fst).mul
        (Real.continuous_cos.measurable.comp ((measurable_const.mul measurable_snd).sub_const θ))
    rw [integral_map hπ.aemeasurable hi,
      integral_prod_mul (fun x => a x) (fun z => Real.cos (k * z - θ))]
    exact hmode a k θ
  apply closedLineZeroSectionProductRow_eq_of_separated_heat P X e s t hst y
  intro a b
  have hi : AEStronglyMeasurable (fun p : X s × ℝ => a p.1 * b p.2) (ξ.map π) :=
    ((a.continuous.measurable.comp measurable_fst).mul
      (b.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  calc
    _ = ∫ p : X s × ℝ, a p.1 * b p.2 ∂ξ.map π := (integral_map hπ.aemeasurable hi).symm
    _ = _ := by rw [hprod, integral_prod_mul]

end RicciFlow.VolumeDichotomy
