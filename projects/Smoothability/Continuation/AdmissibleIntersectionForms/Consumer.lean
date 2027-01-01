import Continuation.AdmissibleIntersectionForms.All
import Smoothability.Realization.Sphere

/-! The original four-sphere realizes the empty even form in the explicit list. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson TauCeti.IntegralLattice
open Smoothability Smoothability.Realization

example (u : integralSingularHomology 4 Sphere4) (hu : IsFundamentalClass4 u) :
    HasAdmissibleIntersectionForm u ∧
      Nonempty ((intersectionForm u).IsometryEquiv (e8HyperbolicLattice 1 0 0).integralForm) := by
  have h := intersectionForm_empty_even_of_rank_zero u hu sphere4_integralH2_finrank
  exact ⟨Or.inr ⟨1, isUnit_one, 0, 0, h⟩, h⟩
