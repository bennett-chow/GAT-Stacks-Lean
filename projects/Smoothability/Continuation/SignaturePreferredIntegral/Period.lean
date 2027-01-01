import Continuation.SignaturePreferredIntegral.Piece
import Continuation.SignatureSupportedPeriod.Globalization
import Continuation.SignatureParameterDerivative.Ball

/-! The original tangent-selected integral class has the geometric period of every top form. -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.DeRham IndexTheory.SpinCIndex.IntegralRealSmoothHomology
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
namespace IndexTheory.DeRham
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T2Space M] [CompactSpace M]

/-- The chart-signed integral class gives the metric top-form integral, with coefficient +1. -/
theorem tangentOrientedIntegralClass_topPeriod (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4)
    (η : (exteriorDerivativeLinearMap (IM := I₄) (M := M) 4).ker) :
    kroneckerPairing I₄ M 4 (deRhamHom 4 (closedFormToDeRham 4 η))
        (integralRealSmoothHomology I₄ 4 (tangentOrientedIntegralClass o)) =
      integralTopForm g o (η : DifferentialForm I₄ M 4) := by
  choose ψ A hcenter _ hA using fun p : M =>
    exists_affine_orientedBallParam_of_isInteriorPoint o p BoundarylessManifold.isInteriorPoint
  exact period_of_selected_parameters g o ψ hcenter
    (fun p _ _ hr α hs => (hA p).integralTopForm_eq_integralSimplex g hr.le α hs)
    (tangentOrientedIntegralClass_isSmoothFundamental o) η

/-- The ordinary singular cup pairing of two integrated classes on the original signed integral
four-class equals the geometric integral of their native wedge. -/
theorem singularCupPairing_integrated_eq_wedgeIntegral (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) (α β : DifferentialForm I₄ M 2)
    (hα : exteriorDerivative α = 0) (hβ : exteriorDerivative β = 0) :
    let u := tangentOrientedIntegralClass o
    let e := singularToSmoothCohomologyEquiv 2 (smoothToSingularHomologyMap_bijective I₄ M 2)
    singularCupPairing (SpinCIndex.IntegralRealHomology.coefficientHomology 4 u)
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨α, hα⟩)))
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨β, hβ⟩))) =
      integralTopForm g o (wedge α β) :=
  (singularCupPairing_integrated_closed_forms _ α β hα hβ).trans
    (tangentOrientedIntegralClass_topPeriod g o ⟨wedge α β, exteriorDerivative_wedge_eq_zero hα hβ⟩)
end IndexTheory.DeRham
