/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionEulerClass
public import Smoothability.Kummer.ResolutionProper
public import Smoothability.Kummer.ResolutionThomFibers
public import Smoothability.Topology.IntegralRelativeCohomologyCoefficients
public import Smoothability.Topology.CompactSupportProperPullback
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.Euclidean

/-! # The actual Thom class with compact support on the resolution -/

public section
noncomputable section

open CategoryTheory Set TopologicalSpace DifferentialGeometry.Topology

namespace Smoothability.Kummer

local instance resolutionCompactThomLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

/-- The compact support is the actual exceptional fibre. -/
@[expose] def resolutionExceptionalSupport : Compacts Resolution :=
  ⟨resolutionMap ⁻¹' {coneVertex}, isCompact_exceptionalFibre⟩

/-- The original integral relative cohomology representative of the constructed Thom class. -/
@[expose] def resolutionIntegralThomClass :
    integralRelativeCohomology 2 (resolutionExceptionalSupport : Set Resolution)ᶜ :=
  (integralRelativeCohomologyModuleEquiv 2 _).symm resolutionThomClass

/-- The same Thom class, in the actual direct limit over compact supports. -/
@[expose] def resolutionCompactThomClass : integralCompactlySupportedCohomology 2 Resolution :=
  integralRelativeToCompactlySupportedCohomology 2 resolutionExceptionalSupport
    resolutionIntegralThomClass

/-- The original affine fibre over the origin in the first base chart. -/
@[expose] def resolutionOriginFiber : C(ℂ, Resolution) :=
  ⟨fun s => OpenGluing.left resolutionTransition (s, 0), by fun_prop⟩

/-- This whole fibre is proper: its fibre coordinate has a global continuous extension. -/
theorem isProperMap_resolutionOriginFiber : IsProperMap resolutionOriginFiber := by
  let g : C(Resolution, ℂ) := ⟨fun x => (resolutionMap x).1.1, by fun_prop⟩
  apply isProperMap_of_comp_of_t2 resolutionOriginFiber.continuous g.continuous
  have h : g ∘ resolutionOriginFiber = id := by
    funext s
    change (resolutionMap (OpenGluing.left resolutionTransition (s, 0))).1.1 = s
    rw [resolutionMap_left]
    rfl
  rw [h]
  exact isProperMap_id

/-- The exceptional fibre meets this actual affine fibre exactly at its origin. -/
theorem resolutionOriginFiber_preimage_exceptional :
    resolutionOriginFiber ⁻¹' (resolutionExceptionalSupport : Set Resolution) = {0} := by
  ext s
  change resolutionMap (OpenGluing.left resolutionTransition (s, 0)) = coneVertex ↔ s = 0
  rw [resolutionMap_left, resolutionMapLeft_eq_vertex]

/-- The origin fibre as a map of the original relative pairs. -/
@[expose] def resolutionOriginFiberPair :
    TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) ⟶ resolutionThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom resolutionOriginFiber) (fun s hs => by
    change resolutionMap (resolutionOriginFiber s) ≠ coneVertex
    intro he
    exact hs ((Set.ext_iff.mp resolutionOriginFiber_preimage_exceptional s).mp he))

/-- This is the previously normalized actual first-chart fibre. -/
theorem resolutionOriginFiberPair_eq :
    resolutionOriginFiberPair = resolutionLeftFiberPairMap 0 := by
  apply TopPair.hom_ext_of_fst
  ext s
  erw [resolutionOriginFiberPair, TopPair.ofSubsetMap_fst_apply,
    resolutionLeftFiberPairMap_fst]
  rfl

/-- The original integral class restricts to the original local complex Thom class. -/
theorem resolutionIntegralThomClass_fiber :
    integralRelativeCohomologyMap 2 resolutionOriginFiber
      (show MapsTo resolutionOriginFiber ({0}ᶜ : Set ℂ)
        (resolutionExceptionalSupport : Set Resolution)ᶜ from fun s hs => by
          intro he
          exact hs ((Set.ext_iff.mp resolutionOriginFiber_preimage_exceptional s).mp he))
      resolutionIntegralThomClass =
        (integralRelativeCohomologyModuleEquiv 2 ({0}ᶜ : Set ℂ)).symm complexLocalThomClass := by
  apply (integralRelativeCohomologyModuleEquiv 2 ({0}ᶜ : Set ℂ)).injective
  rw [integralRelativeCohomologyModuleEquiv_naturality, LinearEquiv.apply_symm_apply]
  change TopPair.singularCohomologyMap resolutionOriginFiberPair 2
    ((integralRelativeCohomologyModuleEquiv 2 _) resolutionIntegralThomClass) = _
  erw [resolutionIntegralThomClass, LinearEquiv.apply_symm_apply,
    resolutionOriginFiberPair_eq, resolutionThomClass_left_fiber]

/-- Proper pullback carries the compact Thom class to the compact local generator on the fibre. -/
theorem resolutionCompactThomClass_fiber :
    integralCompactlySupportedCohomologyProperPullback 2 resolutionOriginFiber
      isProperMap_resolutionOriginFiber resolutionCompactThomClass =
        integralRelativeToCompactlySupportedCohomology 2 ({0} : Compacts ℂ)
          ((integralRelativeCohomologyModuleEquiv 2 ({0}ᶜ : Set ℂ)).symm
            complexLocalThomClass) := by
  unfold resolutionCompactThomClass
  rw [integralCompactlySupportedCohomologyProperPullback_support 2 resolutionOriginFiber
    isProperMap_resolutionOriginFiber resolutionExceptionalSupport ({0} : Compacts ℂ)
    resolutionOriginFiber_preimage_exceptional.symm
    (show MapsTo resolutionOriginFiber ({0}ᶜ : Set ℂ)
      (resolutionExceptionalSupport : Set Resolution)ᶜ from fun s hs => by
        intro he
        exact hs ((Set.ext_iff.mp resolutionOriginFiber_preimage_exceptional s).mp he)),
    resolutionIntegralThomClass_fiber]

end Smoothability.Kummer
