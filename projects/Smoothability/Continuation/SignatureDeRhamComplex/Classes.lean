import Continuation.SignatureDeRhamComplex.ComplexIso
import Continuation.SignatureDeRhamComplex.Representatives

/-! The form-complex isomorphism preserves both original definitions of a closed form class. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- Restrict the identity on underlying sections to closed forms. -/
def closedFormToSmoothForm (k : ℕ) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker →ₗ[ℝ] TauCeti.closedForms I M k :=
  (differentialFormEquivSmoothForm I M k).toLinearMap.restrict fun α hα => by
    apply (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr
    change TauCeti.mextDerivₗ I k (differentialFormEquivSmoothForm I M k α) = 0
    rw [← differentialFormEquivSmoothForm_exteriorDerivative]
    have hd : exteriorDerivative α = 0 := hα
    rw [hd, map_zero]

/-- The isomorphism on cohomology induced by the actual form-complex isomorphism. -/
def deRhamCohomologyEquivSmoothForm (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≃ₗ[ℝ] TauCeti.deRhamCohomology I M k :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℕ) k).mapIso
    (deRhamComplexIso I M)).toLinearEquiv

/-- On an actual closed representative the comparison induces the pinned smooth-form class. -/
theorem deRhamCohomologyEquivSmoothForm_closedFormToDeRham (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    deRhamCohomologyEquivSmoothForm I M k (closedFormToDeRham k α) =
      TauCeti.deRhamCohomology.mk I k (closedFormToSmoothForm I M k α) := by
  change HomologicalComplex.homologyMap (deRhamComplexIso I M).hom k (closedFormToDeRham k α) = _
  apply homologyMap_eq_of_representatives _ k (djClosedFormToDeRham_homologyι k α)
  rw [TauCeti.deRhamCohomology.mk_eq_moduleCatHomologyClass,
    HomologicalComplex.moduleCatHomologyClass_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.homology_π_ι, ModuleCat.comp_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, deRhamComplexIso_hom_f_apply]
  rfl

end IndexTheory.DeRham
