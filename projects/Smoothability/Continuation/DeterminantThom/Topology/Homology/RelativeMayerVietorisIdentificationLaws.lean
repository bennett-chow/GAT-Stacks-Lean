/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeMayerVietorisTerms

/-! # RelativeMayerVietorisIdentificationLaws
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RelativeMayerVietorisIdentificationLaws
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison IntegralRelativeMayerVietoris
open IntegralRelativeMayerVietorisTerms IntegralDualRelativeIdentification
universe u

theorem kernelBiproduct_hom_inclusion {C : Type*} [Category* C] [Abelian C]
    {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (KernelBiproduct.iso f g).hom ≫ biprod.map (kernel.ι f) (kernel.ι g) =
      kernel.ι (biprod.map f g) :=
  (kernelIsKernel (biprod.map f g)).conePointUniqueUpToIso_hom_comp
    (KernelBiproduct.isLimit f g) WalkingParallelPair.zero

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original relative inclusion is respected by the actual kernel
identification, including the exact underlying absolute cochain map. -/
theorem kernelPairIso_hom_inclusion (A : Set X) (f : C(Y, X)) (e : Y ≃ₜ A)
    (he : ∀ y, f y = (e y).val) :
    (kernelPairIso A f e he).hom ≫ integralRelativeCochainInclusion A =
      kernel.ι (dualMap (integralSingularChainMap f)) ≫ (integralSingularCochainsDualIso X).hom :=
  kernel.lift_ι _ _ _

/-- The first-term identification respects the same actual small-cochain inclusion. -/
theorem firstIso_hom_inclusion (S A B : Set X) :
    (firstIso S A B).hom ≫
      kernel.ι (IntegralCompatibleRelativeCochains.restriction S (twoSetCover A B)
        (twoSetCover (onSubspace S A) (onSubspace S B)) (cover_maps S A B)) =
      (kernel.ι (restrictionRow S A B)).τ₁ := by
  change (PreservesKernel.iso ShortComplex.π₁ (restrictionRow S A B)).hom ≫
    kernel.ι ((restrictionRow S A B).τ₁) = _
  rw [PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι (restrictionRow S A B) ShortComplex.π₁

/-- The full-to-small comparison preserves the original relative inclusion. -/
theorem comparison_inclusion (S A B : Set X) :
    comparison S A B ≫ (kernel.ι (restrictionRow S A B)).τ₁ =
      integralRelativeCochainInclusion S ≫ IntegralSmallCochainComparison.comparison
        (twoSetCover A B) := by
  unfold IntegralRelativeMayerVietoris.comparison
  rw [Category.assoc, ← firstIso_hom_inclusion S A B, Iso.inv_hom_id_assoc]
  exact kernel.lift_ι _ _ _

end IndexTheory.Index.RelativeMayerVietorisIdentificationLaws
