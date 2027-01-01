import Continuation.SignatureDeRhamProduct.Multiplicativity

/-! Ordinary cup pairing evaluated on the smooth period of a wedge of two closed forms. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The ordinary cup pairing of the two integrated classes equals the period of their
original wedge on the canonical smooth lift of the same four-class. -/
theorem singularCupPairing_integrated_closed_forms
    (μ : (ssetChains (TopCat.toSSet.obj (TopCat.of M))).homology 4)
    (α β : DifferentialForm I M 2) (hα : exteriorDerivative α = 0)
    (hβ : exteriorDerivative β = 0) :
    let e := singularToSmoothCohomologyEquiv 2 (smoothToSingularHomologyMap_bijective I M 2)
    singularCupPairing μ
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨α, hα⟩)))
        (e.symm (deRhamHom 2 (closedFormToDeRham 2 ⟨β, hβ⟩))) =
      kroneckerPairing I M 4
        (deRhamHom 4 (closedFormToDeRham 4 ⟨wedge α β, exteriorDerivative_wedge_eq_zero hα hβ⟩))
        ((smoothToSingularHomologyEquiv I 4).symm μ) := by
  let e := singularToSmoothCohomologyEquiv 2 (smoothToSingularHomologyMap_bijective I M 2)
  have recover (x : smoothSingularCohomology I M 2) :
      singularToSmoothCohomology I M 2 (e.symm x) = x := e.apply_symm_apply x
  dsimp only
  rw [singularCupPairing_eq_cupPairing_smoothLift I, cupPairing_apply,
    deRhamHom_wedge_two_two α β hα hβ, recover, recover]
end IndexTheory.DeRham
