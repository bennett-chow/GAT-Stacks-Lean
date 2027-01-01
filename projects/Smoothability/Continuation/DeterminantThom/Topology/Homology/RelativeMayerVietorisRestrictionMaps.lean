/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.RelativeMayerVietorisIdentificationLaws

/-! # RelativeMayerVietorisRestrictionMaps
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RelativeMayerVietorisRestrictionMaps
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison IntegralRelativeMayerVietoris
open IntegralRelativeMayerVietorisTerms IntegralDualRelativeIdentification
open RelativeMayerVietorisIdentificationLaws
universe u

@[reassoc]
theorem kernelBiproduct_left {C : Type*} [Category* C] [Abelian C]
    {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (KernelBiproduct.iso f g).hom ≫ biprod.fst ≫ kernel.ι f =
      kernel.ι (biprod.map f g) ≫ biprod.fst := by
  have h := congrArg (fun q => q ≫ (biprod.fst : X ⊞ Y ⟶ X))
    (kernelBiproduct_hom_inclusion f g)
  simpa only [Category.assoc, biprod.map_fst] using h

@[reassoc]
theorem kernelBiproduct_right {C : Type*} [Category* C] [Abelian C]
    {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (KernelBiproduct.iso f g).hom ≫ biprod.snd ≫ kernel.ι g =
      kernel.ι (biprod.map f g) ≫ biprod.snd := by
  have h := congrArg (fun q => q ≫ (biprod.snd : X ⊞ Y ⟶ Y))
    (kernelBiproduct_hom_inclusion f g)
  simpa only [Category.assoc, biprod.map_snd] using h

@[reassoc]
theorem dual_comp {K L M : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) (g : L ⟶ M) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f :=
  IntegralSmallRelativeNaturality.dualMap_comp f g

variable {X : Type u} [TopologicalSpace X]

@[reassoc]
theorem carrierKernelIso_inclusion (S A : Set X) :
    (carrierKernelIso S A).hom ≫ integralRelativeCochainInclusion (onSubspace A S) =
      kernel.ι (dualMap (integralSingularChainMap (carrierMap S A))) ≫
        (integralSingularCochainsDualIso A).hom :=
  kernelPairIso_hom_inclusion _ _ _ _

/-- The first projection of the actual middle identification retains the
original cochain restriction, at the level of the absolute carrier inclusion. -/
theorem middle_left_inclusion (S A B : Set X) :
    (middleIso S A B).hom ≫ biprod.fst ≫ integralRelativeCochainInclusion (onSubspace A S) =
      (kernel.ι (restrictionRow S A B)).τ₂ ≫
        dualMap (biprod.inl : integralSingularChains A ⟶ integralSingularChains A ⊞
          integralSingularChains B) ≫
          (integralSingularCochainsDualIso A).hom := by
  dsimp only [middleIso, id, Iso.trans_hom, biprod.mapIso_hom, kernel.mapIso_hom, kernel.map]
  simp only
    [biprod.mapIso_hom, kernel.mapIso_hom, kernel.map, Category.assoc, biprod.map_fst_assoc,
      carrierKernelIso_inclusion, kernelBiproduct_left_assoc]
  rw [kernel.lift_ι_assoc]
  simp only [IntegralDualBiproduct.iso, Category.assoc, biprod.lift_fst_assoc]
  rw [PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι_assoc (restrictionRow S A B) ShortComplex.π₂
    (dualMap (biprod.inl : integralSingularChains A ⟶ integralSingularChains A ⊞
      integralSingularChains B) ≫
      (integralSingularCochainsDualIso A).hom)

/-- The second projection satisfies the same literal inclusion identity. -/
theorem middle_right_inclusion (S A B : Set X) :
    (middleIso S A B).hom ≫ biprod.snd ≫ integralRelativeCochainInclusion (onSubspace B S) =
      (kernel.ι (restrictionRow S A B)).τ₂ ≫
        dualMap (biprod.inr : integralSingularChains B ⟶ integralSingularChains A ⊞
          integralSingularChains B) ≫
          (integralSingularCochainsDualIso B).hom := by
  dsimp only [middleIso, id, Iso.trans_hom, biprod.mapIso_hom, kernel.mapIso_hom, kernel.map]
  simp only
    [biprod.mapIso_hom, kernel.mapIso_hom, kernel.map, Category.assoc, biprod.map_snd_assoc,
      carrierKernelIso_inclusion, kernelBiproduct_right_assoc]
  rw [kernel.lift_ι_assoc]
  simp only [IntegralDualBiproduct.iso, Category.assoc, biprod.lift_snd_assoc]
  rw [PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι_assoc (restrictionRow S A B) ShortComplex.π₂
    (dualMap (biprod.inr : integralSingularChains B ⟶ integralSingularChains A ⊞
      integralSingularChains B) ≫
      (integralSingularCochainsDualIso B).hom)

/-- The original relative restriction to an actual base subspace. -/
def restriction (S A : Set X) :
    integralRelativeCochains S ⟶ integralRelativeCochains (onSubspace A S) :=
  integralRelativeCochainMap (singularSubspaceInclusion A) (show MapsTo
    (singularSubspaceInclusion A) (onSubspace A S) S from fun _ h => h)

/-- Original absolute cochains restrict through small chains to each member
by the literal subspace pullback. -/
theorem small_comparison_member {ι : Type*} (U : ι → Set X) (i : ι) :
    IntegralSmallCochainComparison.comparison U ≫
      dualMap (integralSingularChainToSmall U i) ≫
        (integralSingularCochainsDualIso (U i)).hom =
      integralSingularCochainMap (singularSubspaceInclusion (U i)) := by
  unfold IntegralSmallCochainComparison.comparison
  rw [Category.assoc, ← dual_comp_assoc,
    integralSingularChainToSmall_inclusion]
  have hn : dualMap (integralSingularChainMap (singularSubspaceInclusion (U i))) ≫
      (integralSingularCochainsDualIso (U i)).hom =
      (integralSingularCochainsDualIso X).hom ≫
        integralSingularCochainMap (singularSubspaceInclusion (U i)) :=
    (integralSingularCochainsDualIso_natural (singularSubspaceInclusion (U i))).symm
  rw [hn]
  simp only [Iso.inv_hom_id_assoc]

/-- The absolute first component is the original restriction to A. -/
theorem absolute_left (A B : Set X) :
    IntegralSmallCochainComparison.comparison (twoSetCover A B) ≫
      (IntegralTwoSetCochainSequence.sequence A B).f ≫
        dualMap (biprod.inl : integralSingularChains A ⟶ integralSingularChains A ⊞
          integralSingularChains B) ≫
          (integralSingularCochainsDualIso A).hom =
      integralSingularCochainMap (singularSubspaceInclusion A) := by
  change IntegralSmallCochainComparison.comparison (twoSetCover A B) ≫
    dualMap (IntegralTwoSetChainSequence.sum A B) ≫ dualMap biprod.inl ≫ _ = _
  rw [← dual_comp_assoc]
  simp only [IntegralTwoSetChainSequence.sum, biprod.inl_desc]
  exact small_comparison_member (twoSetCover A B) false

/-- The absolute second component is the original restriction to B. -/
theorem absolute_right (A B : Set X) :
    IntegralSmallCochainComparison.comparison (twoSetCover A B) ≫
      (IntegralTwoSetCochainSequence.sequence A B).f ≫
        dualMap (biprod.inr : integralSingularChains B ⟶ integralSingularChains A ⊞
          integralSingularChains B) ≫
          (integralSingularCochainsDualIso B).hom =
      integralSingularCochainMap (singularSubspaceInclusion B) := by
  change IntegralSmallCochainComparison.comparison (twoSetCover A B) ≫
    dualMap (IntegralTwoSetChainSequence.sum A B) ≫ dualMap biprod.inr ≫ _ = _
  rw [← dual_comp_assoc]
  simp only [IntegralTwoSetChainSequence.sum, biprod.inr_desc]
  exact small_comparison_member (twoSetCover A B) true

/-- Under the actual first and middle identifications, the Mayer–Vietoris
map is the original relative restriction to A. -/
theorem comparison_left (S A B : Set X) :
    IntegralRelativeMayerVietoris.comparison S A B ≫
      (IntegralRelativeMayerVietoris.sequence S A B).f ≫
        (middleIso S A B).hom ≫ biprod.fst = restriction S A := by
  let : Mono (integralRelativeCochainInclusion (onSubspace A S)) := inferInstanceAs
    (Mono (kernel.ι (integralSingularCochainMap (singularSubspaceInclusion (onSubspace A S)))))
  apply (cancel_mono (integralRelativeCochainInclusion (onSubspace A S))).1
  simp only [Category.assoc, middle_left_inclusion]
  have hc : (IntegralRelativeMayerVietoris.sequence S A B).f ≫
      (kernel.ι (restrictionRow S A B)).τ₂ =
      (kernel.ι (restrictionRow S A B)).τ₁ ≫
        (IntegralTwoSetCochainSequence.sequence A B).f :=
    (kernel.ι (restrictionRow S A B)).comm₁₂.symm
  rw [← Category.assoc ((IntegralRelativeMayerVietoris.sequence S A B).f), hc]
  rw [Category.assoc, ← Category.assoc (IntegralRelativeMayerVietoris.comparison S A B),
    comparison_inclusion]
  rw [Category.assoc, absolute_left]
  exact (integralRelativeCochainMap_inclusion (singularSubspaceInclusion A) (fun _ h => h)).symm

/-- The second component is the original relative restriction to B. -/
theorem comparison_right (S A B : Set X) :
    IntegralRelativeMayerVietoris.comparison S A B ≫
      (IntegralRelativeMayerVietoris.sequence S A B).f ≫
        (middleIso S A B).hom ≫ biprod.snd = restriction S B := by
  let : Mono (integralRelativeCochainInclusion (onSubspace B S)) := inferInstanceAs
    (Mono (kernel.ι (integralSingularCochainMap (singularSubspaceInclusion (onSubspace B S)))))
  apply (cancel_mono (integralRelativeCochainInclusion (onSubspace B S))).1
  simp only [Category.assoc, middle_right_inclusion]
  have hc : (IntegralRelativeMayerVietoris.sequence S A B).f ≫
      (kernel.ι (restrictionRow S A B)).τ₂ =
      (kernel.ι (restrictionRow S A B)).τ₁ ≫
        (IntegralTwoSetCochainSequence.sequence A B).f :=
    (kernel.ι (restrictionRow S A B)).comm₁₂.symm
  rw [← Category.assoc ((IntegralRelativeMayerVietoris.sequence S A B).f), hc]
  rw [Category.assoc, ← Category.assoc (IntegralRelativeMayerVietoris.comparison S A B),
    comparison_inclusion]
  rw [Category.assoc, absolute_right]
  exact (integralRelativeCochainMap_inclusion (singularSubspaceInclusion B) (fun _ h => h)).symm

end IndexTheory.Index.RelativeMayerVietorisRestrictionMaps
