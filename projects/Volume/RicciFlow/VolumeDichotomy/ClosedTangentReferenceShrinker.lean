/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentShrinkerHomothety

/-! # Checking the smooth shrinking realization on one reference slice

The reference slice may be singular. A realization there is required only
when every one of its points is intrinsically four-dimensionally regular.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Transport the conditional smooth-slice realization at a fixed negative
time to the exact conditional field of the published tangent contract. -/
theorem closedTangent_shrinking_slices_of_regular_reference
    {I : Set ℝ} (T : MetricFlowPair.{u} I)
    (hsol : IsMetricSoliton (tangentNegativeFlow T) (tangentNegativeConjugate T))
    (s₀ : T.times) (hs₀ : (s₀ : ℝ) < 0)
    (href : (∀ x : T.flow.Slice s₀, IsMetricRegularPoint 4 x) →
      Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice s₀))) :
    ∀ s : T.times, (s : ℝ) < 0 →
      (∀ x : T.flow.Slice s, IsMetricRegularPoint 4 x) →
      Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice s)) := by
  intro s hs hreg
  have hreg₀ := metricSoliton_metricRegular_all_slices hsol 4 ⟨s,s.2,hs⟩ hreg
    ⟨s₀,s₀.2,hs₀⟩
  obtain ⟨R₀⟩ := href hreg₀
  exact closedTangent_shrinking_slices_of_one T hsol s₀ hs₀ R₀ s hs

end RicciFlow.VolumeDichotomy
