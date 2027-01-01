/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CircleHomology
public import Smoothability.Topology.RelativeCupEvaluation
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Topology.Homotopy.PuncturedStarConvex
public import TauCeti.Analysis.Complex.Circle

/-! # Local singular degree in the complex plane from winding -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap

namespace Smoothability

/-- Radial projection of the punctured complex plane onto the unit circle, with the original
unit-circle inclusion as homotopy inverse. -/
@[expose] def puncturedComplexCircleHomotopyEquiv : ({0}ᶜ : Set ℂ) ≃ₕ Circle :=
  (complSingletonHomotopyEquivSphere (0 : ℂ)).trans Circle.homeomorphSphere.symm.toHomotopyEquiv

@[simp]
theorem puncturedComplexCircleHomotopyEquiv_apply (z : ({0}ᶜ : Set ℂ)) :
    (puncturedComplexCircleHomotopyEquiv z : ℂ) = ‖(z : ℂ)‖⁻¹ • (z : ℂ) := by
  change (Circle.homeomorphSphere.symm ((complSingletonHomotopyEquivSphere (0 : ℂ)) z) : ℂ) = _
  rw [Circle.coe_homeomorphSphere_symm_apply, coe_complSingletonHomotopyEquivSphere_apply, sub_zero]

@[simp]
theorem puncturedComplexCircleHomotopyEquiv_symm_apply (z : Circle) :
    ((puncturedComplexCircleHomotopyEquiv.symm z : ({0}ᶜ : Set ℂ)) : ℂ) = z := by
  change (((complSingletonHomotopyEquivSphere (0 : ℂ)).symm (Circle.homeomorphSphere z)) : ℂ) = _
  rw [coe_complSingletonHomotopyEquivSphere_symm_apply, add_zero, Circle.coe_homeomorphSphere_apply]

/-- The actual relative connecting map identifies local two-dimensional homology with the
first homology of the punctured plane. -/
@[expose] def complexLocalHomologyConnectingEquiv :
    relativeModuleHomology ℤ (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)) 2 ≃ₗ[ℤ]
      singularModuleHomology ℤ 1 ({0}ᶜ : Set ℂ) := by
  let P := TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
  let R := ModuleCat.of ℤ ℤ
  let : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace ℂ)
  exact ((asIso (P.reducedSingularHomologyδ R 1)) ≪≫
    (reducedSingularHomologySuccIso R 0).app P.snd).toLinearEquiv

/-- The equivalence's forward map is the original relative connecting homomorphism. -/
theorem complexLocalHomologyConnectingEquiv_apply
    (a : relativeModuleHomology ℤ (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)) 2) :
    complexLocalHomologyConnectingEquiv a =
      ((TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).singularHomologyδ
        (ModuleCat.of ℤ ℤ) 2 1) a := by
  change ((TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).reducedSingularHomologyδ
    (ModuleCat.of ℤ ℤ) 1 ≫
    (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).hom.app _ ) a = _
  rw [reducedSingularHomologySuccIso_hom, TopPair.reducedSingularHomologyδ_comp_ι]
  rfl

/-- Local homology at zero is identified with circle homology by the actual connecting map
and radial retraction. -/
@[expose] def complexLocalHomologyCircleEquiv :
    relativeModuleHomology ℤ (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)) 2 ≃ₗ[ℤ]
      singularModuleHomology ℤ 1 Circle :=
  complexLocalHomologyConnectingEquiv.trans
    (singularModuleHomologyHomotopyEquiv ℤ 1 puncturedComplexCircleHomotopyEquiv)

local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)

/-- The normalized direction of a map of the punctured-plane pair on its unit-circle boundary. -/
@[expose] def complexLocalBoundaryMap (f : Pℂ ⟶ Pℂ) : C(Circle, Circle) :=
  puncturedComplexCircleHomotopyEquiv.toFun.comp
    ((TopPair.Hom.snd f).hom.comp puncturedComplexCircleHomotopyEquiv.invFun)

/-- The boundary map uses the original continuous map and positive radial normalization. -/
theorem complexLocalBoundaryMap_ofSubsetMap_apply (f : C(ℂ, ℂ))
    (hf : Set.MapsTo f ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ)) (z : Circle) :
    (complexLocalBoundaryMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) z : ℂ) =
      ‖f (z : ℂ)‖⁻¹ • f (z : ℂ) := by
  change (puncturedComplexCircleHomotopyEquiv
    ((TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom f) hf))
      (puncturedComplexCircleHomotopyEquiv.symm z)) : ℂ) = _
  erw [puncturedComplexCircleHomotopyEquiv_apply, TopPair.ofSubsetMap_snd_apply]
  rw [puncturedComplexCircleHomotopyEquiv_symm_apply]
  rfl

/-- The connecting equivalence intertwines the actual relative and punctured-space maps. -/
theorem complexLocalHomologyConnectingEquiv_map (f : Pℂ ⟶ Pℂ)
    (a : relativeModuleHomology ℤ Pℂ 2) :
    complexLocalHomologyConnectingEquiv
        (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) 2 a) =
      singularModuleHomologyMap ℤ 1 (TopPair.Hom.snd f).hom
        (complexLocalHomologyConnectingEquiv a) := by
  rw [complexLocalHomologyConnectingEquiv_apply, complexLocalHomologyConnectingEquiv_apply]
  exact (ConcreteCategory.congr_hom
    ((Pℂ).singularHomologyδ_naturality (ModuleCat.of ℤ ℤ) f 2 1) a).symm

/-- The original local action becomes the actual normalized boundary action on circle homology. -/
theorem complexLocalHomologyCircleEquiv_map (f : Pℂ ⟶ Pℂ)
    (a : relativeModuleHomology ℤ Pℂ 2) :
    complexLocalHomologyCircleEquiv
        (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) 2 a) =
      singularModuleHomologyMap ℤ 1 (complexLocalBoundaryMap f)
        (complexLocalHomologyCircleEquiv a) := by
  change singularModuleHomologyHomotopyEquiv ℤ 1 puncturedComplexCircleHomotopyEquiv
    (complexLocalHomologyConnectingEquiv
      (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) 2 a)) = _
  rw [complexLocalHomologyConnectingEquiv_map]
  exact (singularModuleHomologyMap_conjugate ℤ 1 puncturedComplexCircleHomotopyEquiv
    (TopPair.Hom.snd f).hom (complexLocalHomologyConnectingEquiv a)).symm

/-- The local singular-homology degree in the complex plane equals the winding of the actual
normalized boundary map. This identifies the induced endomorphism, not just its rank. -/
theorem complexLocalHomologyMap_eq_winding (f : Pℂ ⟶ Pℂ)
    (a : relativeModuleHomology ℤ Pℂ 2) :
    TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) 2 a =
      Circle.degree (Circle.expLoop.map (complexLocalBoundaryMap f).continuous) • a := by
  apply complexLocalHomologyCircleEquiv.injective
  rw [complexLocalHomologyCircleEquiv_map, singularModuleHomologyMap_circle, map_zsmul]

end Smoothability
