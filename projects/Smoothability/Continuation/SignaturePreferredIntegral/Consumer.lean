import Continuation.SignaturePreferredIntegral.All

/-! Two independent inputs and the original orientation sign enter the geometric cup pairing. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory IndexTheory.DeRham
open IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T2Space M] [CompactSpace M]
example (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (α β : DifferentialForm I₄ M 2)
    (hα : exteriorDerivative α = 0) (hβ : exteriorDerivative β = 0) :
    let e := singularToSmoothCohomologyEquiv 2 (smoothToSingularHomologyMap_bijective I₄ M 2)
    singularCupPairing
        (IntegralRealHomology.coefficientHomology 4 (-tangentOrientedIntegralClass o))
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨α, hα⟩)))
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨β, hβ⟩))) =
      integralTopForm g o.opposite (wedge α β) := by
  rw [← tangentOrientedIntegralClass_opposite]
  exact singularCupPairing_integrated_eq_wedgeIntegral g o.opposite α β hα hβ
