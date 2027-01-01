import Continuation.SignatureUnifiedDeRham.Cochain
import Continuation.DiracOriginalIntegral.FormComparison
import Continuation.SignatureExteriorCovariant.ExteriorComparison
import TauCeti.Geometry.Manifold.DeRham.Basic

/-! The original complex of differential forms and the pinned smooth-form complex agree. -/

noncomputable section
open CategoryTheory DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- Identifying the underlying sections sends the original exterior derivative to the
exterior derivative of the corresponding smooth form. -/
theorem differentialFormEquivSmoothForm_exteriorDerivative (k : ℕ) (α : DifferentialForm I M k) :
    differentialFormEquivSmoothForm I M (k + 1) (exteriorDerivative α) =
      TauCeti.mextDerivₗ I (F := ℝ) k (differentialFormEquivSmoothForm I M k α) := by
  apply Subtype.ext
  rw [TauCeti.mextDerivₗ_apply, differentialFormEquivSmoothForm_apply,
    differentialFormEquivSmoothForm_apply]
  exact funext (exteriorDerivative_eq_mextDeriv α)

/-- The two de Rham cochain complexes are isomorphic by the identity on every form value. -/
def deRhamComplexIso :
    deRhamCochainComplex (IM := I) (M := M) ≅ TauCeti.deRhamComplex I M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k => (differentialFormEquivSmoothForm I M k).toModuleIso ≪≫
      (TauCeti.deRhamComplexXIso I (M := M) k).symm) (by
      intro i j hij
      have hj : i + 1 = j := hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, TauCeti.deRhamComplex_d_apply,
        deRhamCochainComplex_d]
      change (TauCeti.deRhamComplexXIso I (i + 1)).inv
        (TauCeti.mextDerivₗ I i ((TauCeti.deRhamComplexXIso I i).hom
          ((TauCeti.deRhamComplexXIso I i).inv (differentialFormEquivSmoothForm I M i α)))) =
        (TauCeti.deRhamComplexXIso I (i + 1)).inv
          (differentialFormEquivSmoothForm I M (i + 1) (exteriorDerivative α))
      rw [Iso.inv_hom_id_apply]
      exact congrArg (fun β : TauCeti.SmoothForm I M ℝ (i + 1) =>
        (TauCeti.deRhamComplexXIso I (M := M) (i + 1)).inv β)
        (differentialFormEquivSmoothForm_exteriorDerivative I M i α).symm)

/-- Evaluation of the forward component is the original degreewise form equivalence. -/
theorem deRhamComplexIso_hom_f (k : ℕ) :
    (deRhamComplexIso I M).hom.f k ≫ (TauCeti.deRhamComplexXIso I k).hom =
      (differentialFormEquivSmoothForm I M k).toModuleIso.hom := by
  change ((differentialFormEquivSmoothForm I M k).toModuleIso.hom ≫
    (TauCeti.deRhamComplexXIso I k).inv) ≫ _ = _
  simp

/-- Evaluation of a forward component on an individual form. -/
theorem deRhamComplexIso_hom_f_apply (k : ℕ) (α : DifferentialForm I M k) :
    (deRhamComplexIso I M).hom.f k α =
      (TauCeti.deRhamComplexXIso I k).inv (differentialFormEquivSmoothForm I M k α) := rfl

end IndexTheory.DeRham
