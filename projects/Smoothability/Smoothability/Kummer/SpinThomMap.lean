/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Kummer.SpinFrameContinuity
public import Smoothability.Topology.ModTwoThomSquare
/-! # The actual Kummer Spin-frame map of original Thom pairs. -/
public section
noncomputable section
open Bundle CategoryTheory Set TauCeti
open scoped Manifold
namespace Smoothability.Kummer
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)
local notation "S" => surfaceSpinBundleCore.TotalSpace
local notation "V" => Fin 4 → ℝ

/-- An actual Spin frame is a linear frame of the original real tangent fibre. -/
@[expose] def surfaceRealSpinFrame (p : S) : V ≃ₗ[ℝ] TangentSpace IR p.proj :=
  (surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p)).toLinearEquiv.trans
    (complexTangentRealification p.proj).toLinearEquiv

/-- Evaluation uses the original real tangent total-space topology. -/
theorem surfaceRealSpinFrame_continuous :
    Continuous (fun p : S × V =>
      (⟨p.1.proj, surfaceRealSpinFrame p.1 p.2⟩ : TangentBundle IR Surface)) :=
  complexTangentRealificationHomeomorph.continuous.comp surfaceSpinBundleFrame_continuous

/-- The genuine frame evaluation map into the original tangent bundle. -/
@[expose] def surfaceSpinFrameMap : TopCat.of (S × V) ⟶ TopCat.of (TangentBundle IR Surface) :=
  TopCat.ofHom ⟨fun p => ⟨p.1.proj, surfaceRealSpinFrame p.1 p.2⟩,
    surfaceRealSpinFrame_continuous⟩

theorem surfaceSpinFrameMap_proj (p : S × V) :
    (surfaceSpinFrameMap p).proj = p.1.proj := rfl

/-- Nonzero vectors map to the original complement of the zero section. -/
theorem surfaceSpinFrameMap_mapsTo :
    MapsTo surfaceSpinFrameMap {p : S × V | p.2 ≠ 0}
      (zeroSectionCompl (ℂ × ℂ) (TangentSpace IR : Surface → Type)) := by
  intro p hp
  apply mem_zeroSectionCompl.mpr
  exact (surfaceRealSpinFrame p.1).map_ne_zero_iff.mpr hp

/-- Frame evaluation on the original pairs of total spaces and nonzero vectors. -/
@[expose] def surfaceSpinThomMap :
    TopPair.ofSubset (X := TopCat.of (S × V)) {p | p.2 ≠ 0} ⟶
      thomPair (ℂ × ℂ) (TangentSpace IR : Surface → Type) :=
  TopPair.ofSubsetMap surfaceSpinFrameMap surfaceSpinFrameMap_mapsTo

/-- The trivial bundle total space has its usual product Thom pair. -/
@[expose] def surfaceSpinTrivialThomProductIso :
    thomPair V (Bundle.Trivial S V) ≅
      TopPair.ofSubset (X := TopCat.of (S × V)) {p | p.2 ≠ 0} :=
  TopPair.ofSubsetIso (Bundle.Trivial.homeomorphProd S V) (fun _ => mem_zeroSectionCompl)

/-- The actual Spin frames map the trivial bundle Thom pair to the tangent Thom pair. -/
@[expose] def surfaceSpinTrivialThomMap :
    thomPair V (Bundle.Trivial S V) ⟶
      thomPair (ℂ × ℂ) (TangentSpace IR : Surface → Type) :=
  surfaceSpinTrivialThomProductIso.hom ≫ surfaceSpinThomMap

/-- Each frame identifies the original nonzero-vector pairs in the two fibres. -/
@[expose] def surfaceSpinFrameFiberIso (p : S) :
    TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V) ≅
      TopPair.ofSubset (X := TopCat.of (TangentSpace IR p.proj))
        ({0}ᶜ : Set (TangentSpace IR p.proj)) :=
  TopPair.ofSubsetIso (surfaceRealSpinFrame p).toContinuousLinearEquiv.toHomeomorph
    (fun _ => (surfaceRealSpinFrame p).map_ne_zero_iff.symm)

/-- The actual fibre square commutes before passing to any cohomology. -/
theorem fiberThomPairMap_comp_surfaceSpinTrivialThomMap (p : S) :
    fiberThomPairMap V (Bundle.Trivial S V) p ≫ surfaceSpinTrivialThomMap =
      (surfaceSpinFrameFiberIso p).hom ≫
        fiberThomPairMap (ℂ × ℂ) (TangentSpace IR : Surface → Type) p.proj := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst surfaceSpinTrivialThomMap
      (TopPair.Hom.fst (fiberThomPairMap V (Bundle.Trivial S V) p) v) =
    TopPair.Hom.fst (fiberThomPairMap (ℂ × ℂ) (TangentSpace IR : Surface → Type) p.proj)
      (TopPair.Hom.fst (surfaceSpinFrameFiberIso p).hom v)
  erw [fiberThomPairMap_fst_apply, fiberThomPairMap_fst_apply]
  unfold surfaceSpinTrivialThomMap surfaceSpinTrivialThomProductIso
    surfaceSpinThomMap surfaceSpinFrameFiberIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom]
  erw [TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
    TopPair.ofSubsetMap_fst_apply]
  rfl
end Smoothability.Kummer
