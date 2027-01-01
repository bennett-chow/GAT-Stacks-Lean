/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.RelativeProductSubset
public import Smoothability.Topology.SpinFourThomProjection
/-! # The original Spin Thom projection in subset-pair coordinates. -/
public section
open CategoryTheory TauCeti
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] [IsSemisimpleRing k] (X : TopCat.{0})
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "G" => TopCat.of (spinGroup (realCliffordForm 4 0))
local notation "R" => ModuleCat.of k k

theorem isIso_relativeHomology_spinFour_subsetThom (n : ℕ)
    (hn : n ≤ Module.finrank ℝ E + 2) :
    IsIso (TopPair.singularHomologyMap
      (topPairNestedSubsetSnd G X (TopCat.of E) ({0}ᶜ : Set E)) R n) := by
  let a := TopPair.singularHomologyMap
    (topPairProdLeftNestedSubsetIso G X (TopCat.of E) ({0}ᶜ : Set E)).hom R n
  let b := TopPair.singularHomologyMap
    (topPairProdLeftSubsetIso X (TopCat.of E) ({0}ᶜ : Set E)).hom R n
  let f := TopPair.singularHomologyMap
    (topPairNestedSubsetSnd G X (TopCat.of E) ({0}ᶜ : Set E)) R n
  let q := TopPair.singularHomologyMap
    (topPairProdLeftSnd G (topPairProdLeft X
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))))) R n
  have : IsIso a := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map
      (topPairProdLeftNestedSubsetIso G X (TopCat.of E) ({0}ᶜ : Set E)).hom)
  have : IsIso b := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map (topPairProdLeftSubsetIso X (TopCat.of E) ({0}ᶜ : Set E)).hom)
  have : IsIso q := isIso_relativeHomology_spinFour_prod_trivialThom k X E n hn
  have he : a ≫ f = q ≫ b := by
    rw [← TopPair.singularHomologyMap_comp, topPairProdLeftNestedSubsetIso_comp_snd,
      TopPair.singularHomologyMap_comp]
  have : IsIso (a ≫ f) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left a f
end Smoothability
