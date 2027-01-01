/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Basic

/-!
# The independent-product cost bounds the extended dual transport distance.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Independent-product transport cost bounds the dual distance, even when infinite. -/
theorem wassersteinOne_le_lintegral_lintegral_edist (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≤ ∫⁻ y, ∫⁻ x, edist x y ∂(μ : Measure X) ∂(ν : Measure X) := by
  apply (wassersteinOne_le_iff μ ν _).2
  intro f hf
  calc
    ENNReal.ofReal ((∫ x, f x ∂(μ : Measure X)) - ∫ y, f y ∂(ν : Measure X)) ≤
        edist (∫ x, f x ∂(μ : Measure X)) (∫ y, f y ∂(ν : Measure X)) := by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = edist (∫ _, (∫ x, f x ∂(μ : Measure X)) ∂(ν : Measure X))
        (∫ y, f y ∂(ν : Measure X)) := by simp
    _ ≤ ∫⁻ y, edist (∫ x, f x ∂(μ : Measure X)) (f y) ∂(ν : Measure X) :=
      edist_integral_le_lintegral_edist (integrable_const _) (f.integrable _)
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      calc
        edist (∫ x, f x ∂(μ : Measure X)) (f y) =
            edist (∫ x, f x ∂(μ : Measure X)) (∫ _, f y ∂(μ : Measure X)) := by simp
        _ ≤ ∫⁻ x, edist (f x) (f y) ∂(μ : Measure X) :=
          edist_integral_le_lintegral_edist (f.integrable _) (integrable_const _)
        _ ≤ _ := lintegral_mono fun x => by simpa using hf x y

end MeasureTheory.ProbabilityMeasure
