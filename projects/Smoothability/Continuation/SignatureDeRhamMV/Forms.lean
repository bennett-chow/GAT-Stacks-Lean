import Continuation.SignatureDeRhamComplex.IntegrationNaturality
import TauCeti.Geometry.Manifold.DeRham.MayerVietoris

/-! The native pair of restrictions and their signed difference on two open sets. -/
noncomputable section
open Manifold CategoryTheory CategoryTheory.Limits DifferentialGeometry.DifferentialForm
open TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] (U V : Opens M)

/-- Pullback of a native form to each member of the cover of the union. -/
def formMVRestrictions :
    deRhamCochainComplex (IM := I) (M := ↥(U ⊔ V)) ⟶
      deRhamCochainComplex (IM := I) (M := U) ⊞ deRhamCochainComplex (IM := I) (M := V) :=
  biprod.lift
    (pullbackCochainMap (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) (contMDiff_inclusion _))
    (pullbackCochainMap (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion _))

/-- Left restriction minus right restriction on the actual intersection. -/
def formMVDifference :
    deRhamCochainComplex (IM := I) (M := U) ⊞ deRhamCochainComplex (IM := I) (M := V) ⟶
      deRhamCochainComplex (IM := I) (M := ↥(U ⊓ V)) :=
  biprod.desc
    (pullbackCochainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _))
    (-pullbackCochainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _))

private theorem pair_square {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {A B D X Y Z : C}
    (f : A ⟶ B) (g : A ⟶ D) (f' : X ⟶ Y) (g' : X ⟶ Z)
    (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ Z) (hf : f ≫ b = a ≫ f') (hg : g ≫ d = a ≫ g') :
    biprod.lift f g ≫ biprod.map b d = a ≫ biprod.lift f' g' := by
  apply biprod.hom_ext <;> simp [hf, hg]

private theorem difference_square {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {A B D X Y Z : C} (f : A ⟶ D) (g : B ⟶ D) (f' : X ⟶ Z) (g' : Y ⟶ Z)
    (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ Z) (hf : f ≫ d = a ≫ f') (hg : g ≫ d = b ≫ g') :
    biprod.desc f (-g) ≫ d = biprod.map a b ≫ biprod.desc f' (-g') := by
  apply biprod.hom_ext' <;> simp [hf, hg]

theorem formMVRestrictions_square :
    formMVRestrictions I U V ≫
      biprod.map (deRhamComplexIso I U).hom (deRhamComplexIso I V).hom =
    (deRhamComplexIso I ↥(U ⊔ V)).hom ≫ (TauCeti.mayerVietorisShortComplex I U V).f := by
  exact pair_square _ _ _ _ _ _ _
    (deRhamComplexIso_pullback (IM := I) (IN := I) _ (contMDiff_inclusion _))
    (deRhamComplexIso_pullback (IM := I) (IN := I) _ (contMDiff_inclusion _))

theorem formMVDifference_square :
    formMVDifference I U V ≫ (deRhamComplexIso I ↥(U ⊓ V)).hom =
    biprod.map (deRhamComplexIso I U).hom (deRhamComplexIso I V).hom ≫
      (TauCeti.mayerVietorisShortComplex I U V).g := by
  exact difference_square _ _ _ _ _ _ _
    (deRhamComplexIso_pullback (IM := I) (IN := I) _ (contMDiff_inclusion _))
    (deRhamComplexIso_pullback (IM := I) (IN := I) _ (contMDiff_inclusion _))

end IndexTheory.DeRham
