import Continuation.GeometricEvenModels.All

/-! The first mixed negative model is the literal oriented Kummer/product sum. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson TauCeti.IntegralLattice
open Smoothability Smoothability.Realization Smoothability.Realization.OrientedFourModel

-- These model equalities test the absence of a geometric neutral summand.
example : evenModel 1 1 0 = kummer.reverse := rfl
example : evenModel (-1) 1 1 = sum kummer product := rfl
example : evenModel 1 0 1 = product := rfl
example : evenModel (-1) 0 0 = sphere := rfl

example :
    Module.finrank ℤ (IntegralH2 (sum kummer product).carrier) = 24 ∧
    intersectionSignature (sum kummer product).fundamental
      (sum kummer product).isFundamental = -16 ∧
    Nonempty ((intersectionForm (sum kummer product).fundamental).IsometryEquiv
      (e8HyperbolicLattice (-1) 2 4).integralForm) := by
  obtain ⟨hr, hs, _⟩ := evenModel_invariants (-1) isUnit_neg_one 1 1
  refine ⟨hr, ?_, evenModel_intersectionForm_isometry (-1) isUnit_neg_one 1 1⟩
  change intersectionSignature (evenModel (-1) 1 1).fundamental
    (evenModel (-1) 1 1).isFundamental = _
  exact hs.trans (by norm_num)
