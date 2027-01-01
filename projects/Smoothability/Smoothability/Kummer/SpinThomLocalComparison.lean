/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Kummer.SpinThomLocalCharts
public import Smoothability.Topology.RelativeMapRestriction
public import Smoothability.Topology.SpinFourThomSubsetProjection
/-! # Original local relative homology comparison for actual Kummer Spin frames. -/
public section
noncomputable section
open Bundle CategoryTheory Set TauCeti
open scoped Manifold
namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)
local notation "S" => surfaceSpinBundleCore.TotalSpace
local notation "G" => TopCat.of (spinGroup (realCliffordForm 4 0))
local notation "V" => Fin 4 → ℝ
local notation "TM" => TangentBundle IR Surface
local notation "πT" => π (ℂ × ℂ) (TangentSpace IR : Surface → Type)
local notation "A" => Set.ofPred (fun p : S × V => Prod.snd p ≠ 0)
local notation "B" => zeroSectionCompl (ℂ × ℂ) (TangentSpace IR : Surface → Type)
variable (a : Surface) (U : Set Surface)
  (hU : U ⊆ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)

/-- The actual restricted tangent pair in local Spin-vector coordinates. -/
@[expose] def surfaceTangentSpinRestrictedPairIso :
    TopPair.interPair (X := TopCat.of TM) (πT ⁻¹' U) B ≅
      TopPair.ofSubset (X := TopCat.of (U × V)) (Prod.snd ⁻¹' ({0}ᶜ : Set V)) :=
  TopPair.ofSubsetIso (surfaceTangentSpinRestrictedHomeomorph a U hU) (fun p => by
    change p.val ∈ B ↔ (surfaceTangentSpinRestrictedHomeomorph a U hU p).2 ≠ 0
    rw [mem_zeroSectionCompl]
    exact (surfaceTangentSpinRestrictedHomeomorph_nonzero a U hU p).symm)

theorem surfaceTangentSpinRestrictedPairIso_hom_fst_apply
    (p : {p : TM // p.proj ∈ U}) :
    TopPair.Hom.fst (surfaceTangentSpinRestrictedPairIso a U hU).hom p =
      surfaceTangentSpinRestrictedHomeomorph a U hU p := by
  unfold surfaceTangentSpinRestrictedPairIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The actual restricted frame pair in coordinates that include the Spin action. -/
@[expose] def surfaceSpinFrameRestrictedPairIso :
    TopPair.interPair (X := TopCat.of (S × V))
      (surfaceSpinFrameMap ⁻¹' (πT ⁻¹' U)) A ≅
      TopPair.ofSubset (X := TopCat.of (G × (U × V))) {p | p.2.2 ∈ ({0}ᶜ : Set V)} :=
  TopPair.ofSubsetIso (surfaceSpinFrameRestrictedHomeomorph a U hU) (fun p =>
    (surfaceSpinFrameRestrictedHomeomorph_nonzero a U hU p).symm)

theorem surfaceSpinFrameRestrictedPairIso_hom_fst_apply
    (p : {p : S × V // p.1.proj ∈ U}) :
    TopPair.Hom.fst (surfaceSpinFrameRestrictedPairIso a U hU).hom p =
      surfaceSpinFrameRestrictedHomeomorph a U hU p := by
  unfold surfaceSpinFrameRestrictedPairIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The original restricted map of pairs is the original product projection in these charts. -/
theorem surfaceSpinFrameRestrictedPairIso_square :
    topPairPreimageMap surfaceSpinFrameMap surfaceSpinFrameMap_mapsTo (πT ⁻¹' U) ≫
        (surfaceTangentSpinRestrictedPairIso a U hU).hom =
      (surfaceSpinFrameRestrictedPairIso a U hU).hom ≫
        topPairNestedSubsetSnd G (TopCat.of U) (TopCat.of V) ({0}ᶜ : Set V) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  change TopPair.Hom.fst (surfaceTangentSpinRestrictedPairIso a U hU).hom
      (TopPair.Hom.fst
        (topPairPreimageMap surfaceSpinFrameMap surfaceSpinFrameMap_mapsTo (πT ⁻¹' U)) p) =
    TopPair.Hom.fst (topPairNestedSubsetSnd G (TopCat.of U) (TopCat.of V) ({0}ᶜ : Set V))
      (TopPair.Hom.fst (surfaceSpinFrameRestrictedPairIso a U hU).hom p)
  erw [surfaceTangentSpinRestrictedPairIso_hom_fst_apply,
    surfaceSpinFrameRestrictedPairIso_hom_fst_apply, topPairPreimageMap_fst]
  unfold topPairNestedSubsetSnd
  erw [TopPair.ofSubsetMap_fst_apply]
  exact surfaceSpinFrameMap_local_coordinates a U hU p

include hU in
/-- The actual Spin-frame map is an original relative homology isomorphism through degree six
on every subset of an original tangent chart. -/
theorem isIso_surfaceSpinFrameMap_local_homology (k : Type) [CommRing k]
    [IsSemisimpleRing k] (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularHomologyMap
      (topPairPreimageMap surfaceSpinFrameMap surfaceSpinFrameMap_mapsTo (πT ⁻¹' U))
        (ModuleCat.of k k) n) := by
  let R := ModuleCat.of k k
  let f := TopPair.singularHomologyMap
    (topPairPreimageMap surfaceSpinFrameMap surfaceSpinFrameMap_mapsTo (πT ⁻¹' U)) R n
  let b := TopPair.singularHomologyMap (surfaceTangentSpinRestrictedPairIso a U hU).hom R n
  let c := TopPair.singularHomologyMap (surfaceSpinFrameRestrictedPairIso a U hU).hom R n
  let q := TopPair.singularHomologyMap
    (topPairNestedSubsetSnd G (TopCat.of U) (TopCat.of V) ({0}ᶜ : Set V)) R n
  have : IsIso b := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map (surfaceTangentSpinRestrictedPairIso a U hU).hom)
  have : IsIso c := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map (surfaceSpinFrameRestrictedPairIso a U hU).hom)
  have : IsIso q := isIso_relativeHomology_spinFour_subsetThom k (TopCat.of U) V n (by
    simpa using hn)
  have he : f ≫ b = c ≫ q := by
    erw [← TopPair.singularHomologyMap_comp, surfaceSpinFrameRestrictedPairIso_square,
      TopPair.singularHomologyMap_comp]
  have : IsIso (f ≫ b) := by
    rw [he]
    exact (asIso c ≪≫ asIso q).isIso_hom
  exact IsIso.of_isIso_comp_right f b
end Smoothability.Kummer
