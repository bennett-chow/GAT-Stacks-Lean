import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.ChristoffelAlgebra

/-!
Coordinate cancellation in the first variation of the curvature operator.
Use https://github.com/qinz1yang/differential-geometry at revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342 (Lean 4.35.0-rc3).
After building the imported module, run from that checkout:
  lake env lean /path/to/CurvatureVariationAlgebra.lean
-/

open DifferentialGeometry.PDE.RicciFlow
open scoped BigOperators

-- The first two slots of Γ are the differentiating field and the input field.
-- In a coordinate frame torsion-freeness makes these slots symmetric.
-- A and dA stand for the variation of Γ and its coordinate derivatives.
namespace RicciFlowStacks

/-- The coordinate formula for the time variation of the curvature operator. -/
theorem curvatureVariation_coordinate_cancellation {ι : Type*} [Fintype ι]
    (Γ A : ι → ι → ι → ℝ) (dA : ι → ι → ι → ι → ℝ)
    (torsionFree : ∀ i k a, Γ i k a = Γ k i a) (i k j m : ι) :
    dA i k j m - dA k i j m
        + (∑ a, (A k j a * Γ i a m + Γ k j a * A i a m))
        - (∑ a, (A i j a * Γ k a m + Γ i j a * A k a m)) =
      covDChristoffelVariation Γ A dA i m k j -
        covDChristoffelVariation Γ A dA k m i j := by
  exact christoffel_curv_variation_algebra Γ A dA torsionFree i k j m

end RicciFlowStacks

#print axioms RicciFlowStacks.curvatureVariation_coordinate_cancellation
