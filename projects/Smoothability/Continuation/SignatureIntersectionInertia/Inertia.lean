import Continuation.SignatureIntersectionInertia.Pairing
import Continuation.SignatureRealCoefficients.Coefficients
import Smoothability.Topology.IntersectionRealSignature

/-! The ordinary real cup pairing is isometric to the actual realified integral pairing. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
open IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralRealSingularComparison
open scoped TensorProduct
namespace Smoothability

/-- Coefficient change is an isometry of the two bilinear forms on every input pair.
No orientation or manifold hypothesis is needed for this coefficient comparison. -/
def integralRealSingularCupIsometry {X : Type*} [TopologicalSpace X]
    [Module.Finite ℤ (integralSingularHomology 2 X)]
    (h₁ : ∀ z : integralSingularHomology 1 X, z = 0) (u : integralSingularHomology 4 X) :
    ((intersectionForm u).baseChange ℝ).IsometryEquiv
      (singularCupPairing (IntegralRealHomology.coefficientHomology 4 u)) where
  toLinearEquiv := integralRealSingularEquivOfH1Zero h₁
  map_app' x y := IntegralRealCupPairing.integralRealSingularMap_cup_pairing_baseChange u x y

@[simp] theorem integralRealSingularCupIsometry_apply {X : Type*} [TopologicalSpace X]
    [Module.Finite ℤ (integralSingularHomology 2 X)]
    (h₁ : ∀ z : integralSingularHomology 1 X, z = 0) (u : integralSingularHomology 4 X)
    (a : ℝ ⊗[ℤ] IntegralH2 X) :
    integralRealSingularCupIsometry h₁ u a = integralRealSingularMap a :=
  rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The original integer signature equals the inertia difference of the ordinary real
singular cup-product pairing on the coefficient image of the same fundamental class. -/
theorem intersectionSignature_eq_singularCupPairing_inertia
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    let Q := LinearMap.BilinMap.toQuadraticMap
      (singularCupPairing (IntegralRealHomology.coefficientHomology 4 u))
    intersectionSignature u hu = (sigPos Q : ℤ) - sigNeg Q := by
  let := integralHomologyTwo_finite u hu
  have h := (integralRealSingularCupIsometry integralHomology_one_eq_zero u).toQuadraticMap
  have he : ((intersectionForm u).baseChange ℝ).toQuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap
        (singularCupPairing (IntegralRealHomology.coefficientHomology 4 u))) := ⟨h⟩
  dsimp only
  rw [intersectionSignature_eq_real_inertia_difference, he.sigPos_eq, he.sigNeg_eq]

end Smoothability
