import Continuation.SignatureDeRhamComplex.Representatives
import Continuation.SignatureUnifiedDeRham.SimplexIntegral
import Continuation.SignatureSmoothHomology.Pairing

/-! The original integration homomorphism is induced by integration over smooth simplices. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type (max u w)} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

variable (I M) in
/-- Integration over smooth simplices as a map of cochain complexes. -/
def deRhamCochainHom : deRhamCochainComplex (IM := I) (M := M) ⟶ smoothCochainComplex I M where
  f k := ModuleCat.ofHom (deRhamCochainMap k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := hij
    subst hj
    rw [deRhamCochainComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact (deRhamCochainMap_exteriorDerivative i α).symm

/-- The de Rham homomorphism is the map induced in cohomology by integration. -/
theorem deRhamHom_eq_homologyMap (k : ℕ) :
    deRhamHom (I := I) (M := M) k =
      (HomologicalComplex.homologyMap (deRhamCochainHom I M) k).hom := by
  apply LinearMap.ext
  intro c
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := M) k c
  have h := deRhamToSmoothCohomology_closedFormToDeRham deRhamCochainMap
    deRhamCochainMap_exteriorDerivative k α
  refine h.trans ?_
  exact (homologyMap_eq_of_representatives (deRhamCochainHom I M) k
    (djClosedFormToDeRham_homologyι k α) (smoothCocycleClass_homologyι k _)).symm

end IndexTheory.DeRham
