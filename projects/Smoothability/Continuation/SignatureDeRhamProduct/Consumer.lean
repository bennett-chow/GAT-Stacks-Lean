import Continuation.SignatureDeRhamProduct.All
import Continuation.SignatureTangentOrientation.Reversal

/-! The two independent closed forms are paired against the signed integral fundamental class. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory.DeRham
open IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open Smoothability IndexTheory.Donaldson
open scoped Manifold ContDiff
local notation "I" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
  [IsManifold I ∞ M] [CompactSpace M]

example
    (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) (hα : exteriorDerivative α = 0)
    (hβ : exteriorDerivative β = 0) :
    let μ := IntegralRealHomology.coefficientHomology 4 (tangentOrientedIntegralClass o)
    let e := singularToSmoothCohomologyEquiv 2 (smoothToSingularHomologyMap_bijective I M 2)
    singularCupPairing μ
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨α, hα⟩)))
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨β, hβ⟩))) =
      kroneckerPairing I M 4
        (deRhamHom 4 (closedFormToDeRham 4 ⟨wedge α β, exteriorDerivative_wedge_eq_zero hα hβ⟩))
        ((smoothToSingularHomologyEquiv I 4).symm μ) := by
  exact singularCupPairing_integrated_closed_forms _ α β hα hβ
