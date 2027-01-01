/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.RelativeMayerVietorisRestrictionMaps

/-! # RelativeMayerVietorisOverlapMaps
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RelativeMayerVietorisOverlapMaps
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison IntegralRelativeMayerVietoris
open IntegralRelativeMayerVietorisTerms RelativeMayerVietorisIdentificationLaws
open RelativeMayerVietorisRestrictionMaps IntegralDualBiproduct
universe u

/-- Contravariant integral dualization retains the actual minus sign. -/
theorem dual_neg {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) :
    dualMap (-f) = -dualMap f := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact map_neg φ.hom _

/-- Dualizing an actual binary lift gives the two original restriction maps. -/
theorem dual_lift {K L M : ChainComplex (ModuleCat.{u} ℤ) ℕ}
    (f : K ⟶ L) (g : K ⟶ M) :
    dualMap (biprod.lift f g) =
      dualMap biprod.inl ≫ dualMap f + dualMap biprod.inr ≫ dualMap g := by
  rw [biprod.lift_eq, dualMap_add, dual_comp, dual_comp]

variable {X : Type u} [TopologicalSpace X]

@[reassoc]
theorem overlap_inclusion (S A B : Set X) :
    (overlapIso S A B).hom ≫ integralRelativeCochainInclusion (onSubspace (A ∩ B) S) =
      (kernel.ι (restrictionRow S A B)).τ₃ ≫
        (integralSingularCochainsDualIso ↥(A ∩ B)).hom := by
  dsimp only [overlapIso, Iso.trans_hom]
  rw [Category.assoc, kernelPairIso_hom_inclusion, ← Category.assoc, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι_assoc (restrictionRow S A B) ShortComplex.π₃
    (integralSingularCochainsDualIso ↥(A ∩ B)).hom

/-- Original inclusion of the overlap in A. -/
def leftMap (A B : Set X) : C(↥(A ∩ B), A) :=
  ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- Original inclusion of the overlap in B. -/
def rightMap (A B : Set X) : C(↥(A ∩ B), B) :=
  ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Original relative restriction from A to the overlap. -/
def leftRestriction (S A B : Set X) :
    integralRelativeCochains (onSubspace A S) ⟶
      integralRelativeCochains (onSubspace (A ∩ B) S) :=
  integralRelativeCochainMap (leftMap A B) (show MapsTo (leftMap A B)
    (onSubspace (A ∩ B) S) (onSubspace A S) from fun _ h => h)

/-- Original relative restriction from B to the overlap. -/
def rightRestriction (S A B : Set X) :
    integralRelativeCochains (onSubspace B S) ⟶
      integralRelativeCochains (onSubspace (A ∩ B) S) :=
  integralRelativeCochainMap (rightMap A B) (show MapsTo (rightMap A B)
    (onSubspace (A ∩ B) S) (onSubspace B S) from fun _ h => h)

/-- The actual absolute overlap map is restriction from A minus restriction
from B, after the original cochain dual identifications. -/
theorem absolute_difference (A B : Set X) :
    (IntegralTwoSetCochainSequence.sequence A B).g ≫
        (integralSingularCochainsDualIso ↥(A ∩ B)).hom =
      dualMap (biprod.inl : integralSingularChains A ⟶ integralSingularChains A ⊞
        integralSingularChains B) ≫
        (integralSingularCochainsDualIso A).hom ≫ integralSingularCochainMap (leftMap A B) -
      dualMap (biprod.inr : integralSingularChains B ⟶ integralSingularChains A ⊞
        integralSingularChains B) ≫
        (integralSingularCochainsDualIso B).hom ≫ integralSingularCochainMap (rightMap A B) := by
  change dualMap (biprod.lift (integralSingularChainMap (leftMap A B))
    (-integralSingularChainMap (rightMap A B))) ≫ _ = _
  rw [dual_lift, dual_neg, Preadditive.comp_neg, Preadditive.add_comp, Preadditive.neg_comp]
  simp only [Category.assoc]
  have hA : dualMap (integralSingularChainMap (leftMap A B)) ≫
      (integralSingularCochainsDualIso ↥(A ∩ B)).hom =
      (integralSingularCochainsDualIso A).hom ≫ integralSingularCochainMap (leftMap A B) :=
    (integralSingularCochainsDualIso_natural (leftMap A B)).symm
  have hB : dualMap (integralSingularChainMap (rightMap A B)) ≫
      (integralSingularCochainsDualIso ↥(A ∩ B)).hom =
      (integralSingularCochainsDualIso B).hom ≫ integralSingularCochainMap (rightMap A B) :=
    (integralSingularCochainsDualIso_natural (rightMap A B)).symm
  rw [hA, hB, sub_eq_add_neg]

/-- The relative Mayer–Vietoris overlap arrow is the difference of the
literal relative restriction maps. -/
theorem difference_identification (S A B : Set X) :
    (IntegralRelativeMayerVietoris.sequence S A B).g ≫ (overlapIso S A B).hom =
      (middleIso S A B).hom ≫ biprod.desc (leftRestriction S A B) (-rightRestriction S A B) := by
  let : Mono (integralRelativeCochainInclusion (onSubspace (A ∩ B) S)) := inferInstanceAs
    (Mono (kernel.ι (integralSingularCochainMap (singularSubspaceInclusion (onSubspace (A ∩ B)
      S)))))
  apply (cancel_mono (integralRelativeCochainInclusion (onSubspace (A ∩ B) S))).1
  rw [Category.assoc, overlap_inclusion, ← Category.assoc]
  have hc : (IntegralRelativeMayerVietoris.sequence S A B).g ≫
      (kernel.ι (restrictionRow S A B)).τ₃ =
      (kernel.ι (restrictionRow S A B)).τ₂ ≫
        (IntegralTwoSetCochainSequence.sequence A B).g :=
    (kernel.ι (restrictionRow S A B)).comm₂₃.symm
  rw [hc, Category.assoc, absolute_difference]
  simp only [biprod.desc_eq, Preadditive.comp_add, Preadditive.add_comp,
    Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
  have hA : leftRestriction S A B ≫
      integralRelativeCochainInclusion (onSubspace (A ∩ B) S) =
      integralRelativeCochainInclusion (onSubspace A S) ≫
        integralSingularCochainMap (leftMap A B) :=
    integralRelativeCochainMap_inclusion (leftMap A B)
    (show MapsTo (leftMap A B) (onSubspace (A ∩ B) S) (onSubspace A S) from fun _ h => h)
  have hB : rightRestriction S A B ≫
      integralRelativeCochainInclusion (onSubspace (A ∩ B) S) =
      integralRelativeCochainInclusion (onSubspace B S) ≫
        integralSingularCochainMap (rightMap A B) :=
    integralRelativeCochainMap_inclusion (rightMap A B)
    (show MapsTo (rightMap A B) (onSubspace (A ∩ B) S) (onSubspace B S) from fun _ h => h)
  change _ = _ ≫ _ ≫ (leftRestriction S A B ≫ _) + -(_ ≫ _ ≫ (rightRestriction S A B ≫ _))
  rw [hA, hB]
  rw [← Category.assoc (biprod.fst), ← Category.assoc (biprod.snd),
    ← Category.assoc (middleIso S A B).hom, middle_left_inclusion,
    ← Category.assoc (middleIso S A B).hom, middle_right_inclusion]
  simp only [Category.assoc, sub_eq_add_neg, Preadditive.comp_add, Preadditive.comp_neg]

end IndexTheory.Index.RelativeMayerVietorisOverlapMaps
