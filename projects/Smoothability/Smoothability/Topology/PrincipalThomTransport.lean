/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PrincipalVectorComparison
public import Smoothability.Topology.GlobalVectorThomTransport

/-! # Original Thom transport induced by the actual principal map

The charts carry the supplied original quadratic forms and orientations. Their actual
principal map supplies the vector homeomorphism and its exact fibre formula. This file
only composes that construction with original Thom-pair and square transport; it does
not assert existence of such charts for an arbitrary tangent bundle.
-/

public section
noncomputable section
open Bundle CategoryTheory Topology TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability.OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {E' : B → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {P' : ∀ x, QuadraticForm ℝ (E' x)} {oE' : ∀ x, Orientation ℝ (E' x) (Fin 4)}

local notation "SO₄" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

variable {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = Set.univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (f : ι → OrientedMetricBundleChart F' E' P' oE')
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (hf : ∀ i, (U i : Set B) ⊆ (f i).chart.baseSet)

variable
  (A : C((cechCocycleBundleCore U (transitionCochain U e he)
    (transitionCochain_isCocycle U e he) hU).TotalSpace,
    (cechCocycleBundleCore U (transitionCochain U f hf)
      (transitionCochain_isCocycle U f hf) hU).TotalSpace))
  (hproj : ∀ p : (cechCocycleBundleCore U (transitionCochain U e he)
    (transitionCochain_isCocycle U e he) hU).TotalSpace, (A p).proj = p.proj)
  (hact : ∀ (p : (cechCocycleBundleCore U (transitionCochain U e he)
    (transitionCochain_isCocycle U e he) hU).TotalSpace) (a : SO₄),
    A (cechCocycleBundleRightTranslation U hU (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) a p) =
      cechCocycleBundleRightTranslation U hU (transitionCochain U f hf)
        (transitionCochain_isCocycle U f hf) a (A p))

local notation "H" => principalVectorHomeomorph U hU e f he hf A hproj hact
local notation "L" => principalFiberEquiv U hU e f he hf A hproj
local notation "hH" => principalVectorHomeomorph_mk U hU e f he hf A hproj hact

/-- The actual principal map induces an isomorphism of the original global Thom pairs. -/
@[expose] def principalThomPairIso : thomPair F E ≅ thomPair F' E' :=
  GlobalVectorThomTransport.thomPairIso H L hH

/-- Its forward ambient map is the principal-induced original vector homeomorphism. -/
theorem principalThomPairIso_hom_fst_apply (p : TotalSpace F E) :
    TopPair.Hom.fst (principalThomPairIso U hU e f he hf A hproj hact).hom p = H p :=
  GlobalVectorThomTransport.thomPairIso_hom_fst_apply H L hH p

/-- Its inverse ambient map is the inverse of that same original vector homeomorphism. -/
theorem principalThomPairIso_inv_fst_apply (p : TotalSpace F' E') :
    TopPair.Hom.fst (principalThomPairIso U hU e f he hf A hproj hact).inv p = (H).symm p :=
  GlobalVectorThomTransport.thomPairIso_inv_fst_apply H L hH p

/-- The principal gauge identifies the original punctured fibre pairs. -/
@[expose] def principalFiberThomPairIso (x : B) :
    TopPair.ofSubset (X := TopCat.of (E x)) ({0}ᶜ : Set (E x)) ≅
      TopPair.ofSubset (X := TopCat.of (E' x)) ({0}ᶜ : Set (E' x)) :=
  GlobalVectorThomTransport.fiberPairIso H L hH x

/-- The fibre-pair map is tied to the actual principal gauge on the original vector. -/
theorem principalFiberThomPairIso_hom_fst_apply (x : B) (v : E x) :
    TopPair.Hom.fst (principalFiberThomPairIso U hU e f he hf A hproj hact x).hom v =
      principalFiberEquiv U hU e f he hf A hproj x v :=
  GlobalVectorThomTransport.fiberPairIso_hom_fst_apply H L hH x v

/-- Forward transport commutes with the original fibre inclusions. -/
theorem fiberThomPairMap_comp_principalThomPairIso_hom (x : B) :
    fiberThomPairMap F E x ≫ (principalThomPairIso U hU e f he hf A hproj hact).hom =
      (principalFiberThomPairIso U hU e f he hf A hproj hact x).hom ≫
        fiberThomPairMap F' E' x :=
  GlobalVectorThomTransport.fiberThomPairMap_comp_hom H L hH x

/-- Inverse transport commutes with the original fibre inclusions. -/
theorem fiberThomPairMap_comp_principalThomPairIso_inv (x : B) :
    fiberThomPairMap F' E' x ≫ (principalThomPairIso U hU e f he hf A hproj hact).inv =
      (principalFiberThomPairIso U hU e f he hf A hproj hact x).inv ≫
        fiberThomPairMap F E x :=
  GlobalVectorThomTransport.fiberThomPairMap_comp_inv H L hH x

/-- The principal-induced map preserves and reflects the original Thom condition.
The explicit model equivalence also handles an empty base and an empty chart index. -/
theorem isThomClass_principalThomPairIso_iff (a : F ≃ₗ[ℝ] F')
    (K : Type) [CommRing K]
    (u : (thomPair F' E').singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F')) :
    IsThomClass F E (TopPair.singularCohomologyMap
      (principalThomPairIso U hU e f he hf A hproj hact).hom
      (Module.finrank ℝ F) (a.finrank_eq.symm ▸ u)) ↔ IsThomClass F' E' u :=
  GlobalVectorThomTransport.isThomClass_transport_iff H L hH a K u

section Canonical

variable (a : F ≃ₗ[ℝ] F') [FiniteDimensional ℝ F]
  [CompactSpace B] [VectorBundle ℝ F E] [VectorBundle ℝ F' E']

/-- The canonical original mod-two Thom classes agree under the principal-induced map. -/
theorem principalThomPairIso_modTwoThomClass :
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap (principalThomPairIso U hU e f he hf A hproj hact).hom
      (Module.finrank ℝ F) (a.finrank_eq.symm ▸ modTwoThomClass F' E') =
        modTwoThomClass F E :=
  GlobalVectorThomTransport.modTwoThomClass_transport H L hH a

omit [FiniteDimensional ℝ F] in
/-- In rank four, transport retains the explicit degree casts of the original classes. -/
theorem principalThomPairIso_modTwoThomClass_four (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap (principalThomPairIso U hU e f he hf A hproj hact).hom 4
      ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E') =
        hF ▸ modTwoThomClass F E :=
  GlobalVectorThomTransport.modTwoThomClass_four_transport H L hH a hF

omit [FiniteDimensional ℝ F] in
/-- The actual principal map intertwines the original relative squares of canonical Thom classes. -/
theorem principalThomPairIso_relativeSqTwoFour_modTwoThomClass
    (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap (principalThomPairIso U hU e f he hf A hproj hact).hom 6
      (relativeSqTwoFour (thomPair F' E')
        ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E')) =
      relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) :=
  GlobalVectorThomTransport.relativeSqTwoFour_modTwoThomClass_transport H L hH a hF

omit [FiniteDimensional ℝ F] in
include hproj hact in
/-- Vanishing of the original relative Thom square is equivalent on the two original bundles. -/
theorem principalThomPairIso_relativeSqTwoFour_modTwoThomClass_eq_zero_iff
    (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0 ↔
      relativeSqTwoFour (thomPair F' E')
        ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E') = 0 :=
  GlobalVectorThomTransport.relativeSqTwoFour_modTwoThomClass_eq_zero_iff H L hH a hF

end Canonical
end Smoothability.OrientedMetricBundleChart
