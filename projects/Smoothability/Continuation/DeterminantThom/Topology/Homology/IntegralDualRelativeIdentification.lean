/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralSmallCochainComparison

/-! # IntegralDualRelativeIdentification
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralDualRelativeIdentification
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def homeoMap (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

/-- Original integral cochains respect a genuine homeomorphism. -/
def cochainsIso (e : X ≃ₜ Y) : integralSingularCochains Y ≅ integralSingularCochains X where
  hom := integralSingularCochainMap (homeoMap e)
  inv := integralSingularCochainMap (homeoMap e.symm)
  hom_inv_id := by
    rw [← integralSingularCochainMap_comp]
    have h : (homeoMap e).comp (homeoMap e.symm) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [h, integralSingularCochainMap_id]
  inv_hom_id := by
    rw [← integralSingularCochainMap_comp]
    have h : (homeoMap e.symm).comp (homeoMap e) = ContinuousMap.id X := by
      ext x; exact e.symm_apply_apply x
    rw [h, integralSingularCochainMap_id]

/-- Identify the actual kernel of the dual of an inclusion written with a
homeomorphic domain, with the literal original relative cochain complex.
The map formula is required explicitly; no replacement of carriers is hidden. -/
def kernelPairIso (A : Set X) (f : C(Y, X)) (e : Y ≃ₜ A)
    (he : ∀ y, f y = (e y).val) :
    kernel (dualMap (integralSingularChainMap f)) ≅ integralRelativeCochains A := by
  apply kernel.mapIso _ _ (integralSingularCochainsDualIso X)
    ((integralSingularCochainsDualIso Y) ≪≫ cochainsIso e.symm)
  change dualMap (integralSingularChainMap f) ≫
    ((integralSingularCochainsDualIso Y).hom ≫ integralSingularCochainMap (homeoMap e.symm)) =
    (integralSingularCochainsDualIso X).hom ≫ integralSingularCochainMap
      (singularSubspaceInclusion A)
  rw [← Category.assoc]
  rw [show dualMap (integralSingularChainMap f) ≫ (integralSingularCochainsDualIso Y).hom =
      (integralSingularCochainsDualIso X).hom ≫ integralSingularCochainMap f from
        (integralSingularCochainsDualIso_natural f).symm,
    Category.assoc, ← integralSingularCochainMap_comp]
  have h : f.comp (homeoMap e.symm) = singularSubspaceInclusion A := by
    ext x
    exact (he (e.symm x)).trans (congrArg Subtype.val (e.apply_symm_apply x))
  rw [h]

end IndexTheory.Index.IntegralDualRelativeIdentification
