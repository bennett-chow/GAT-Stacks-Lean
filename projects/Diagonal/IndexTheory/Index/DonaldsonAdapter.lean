import IndexTheory.Index.CharacteristicNumbers4
import IndexTheory.Donaldson.Reduction
import IndexTheory.Donaldson.IntersectionForm

/-!
# Conditional consumer of the shared index arithmetic

This module is downstream of both projects; the common `IndexTheory.Index`
entry point does not import it. It reuses the existing integral singular pairing.
All geometric index equalities and the SW nonpositivity bound are explicit
hypotheses. Nothing here proves Dirac Fredholmness or `DonaldsonGoal`.
-/

namespace IndexTheory.Index

noncomputable section
open IndexTheory.Donaldson
open DifferentialGeometry.Topology

/-- Specialize the common real-valued characteristic-number arithmetic to the
existing actual integral intersection pairing. The topology-to-signature and
curvature-to-characteristic-square comparisons are still required to supply
these hypotheses from geometry. -/
theorem negative_index_identity_for_intersectionForm
    {M : Type*} [TopologicalSpace M] (u : integralSingularHomology 4 M)
    (c : IntegralH2 M) (sigma k : ℤ) (p : ℝ)
    (hSignature : (sigma : ℝ) = p / 3)
    (hDirac : (k : ℝ) = (intersectionForm u c c : ℝ) / 8 - p / 24)
    (hNegative : sigma = -(Module.finrank ℤ (IntegralH2 M) : ℤ)) :
    8 * k = intersectionForm u c c + (Module.finrank ℤ (IntegralH2 M) : ℤ) := by
  exact spinC_index_identity_negative_definite _ sigma k _
    (spinC_index_identity_of_real_characteristic_numbers _ sigma k p hSignature hDirac)
    hNegative

/-- Connect the two explicit index formulas and an explicit gauge-theoretic
bound to the unchanged `SWIndexBound` interface. This is only a conditional
consumer: in particular, the existence and nonpositivity of each `k` are not
produced by characteristic-polynomial algebra. -/
theorem swIndexBound_of_closed_index_inputs
    {M : Type*} [TopologicalSpace M] (u : integralSingularHomology 4 M)
    (sigma : ℤ) (p : ℝ)
    (hSignature : (sigma : ℝ) = p / 3)
    (hNegative : sigma = -(Module.finrank ℤ (IntegralH2 M) : ℤ))
    (hDiracBound : ∀ c : IntegralH2 M, IsCharacteristic (intersectionForm u) c →
      ∃ k : ℤ, (k : ℝ) = (intersectionForm u c c : ℝ) / 8 - p / 24 ∧ k ≤ 0) :
    SWIndexBound (intersectionForm u) := by
  intro c hc
  obtain ⟨k, hDirac, hk⟩ := hDiracBound c hc
  exact ⟨k, negative_index_identity_for_intersectionForm u c sigma k p
    hSignature hDirac hNegative, hk⟩

end
end IndexTheory.Index
