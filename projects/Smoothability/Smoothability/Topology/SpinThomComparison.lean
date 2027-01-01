/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFrameLocalSquare
public import Smoothability.Topology.SpinThomNormalization
public import Smoothability.Topology.SpinFourThomSubsetProjection
public import Smoothability.Topology.RelativeFiniteCoverComparison
public import Smoothability.Topology.ModTwoThomClass

/-! # Original global Thom comparison from an actual lifted normalized chart cocycle

The exact local evaluation square makes the original relative map an isomorphism
through degree six. Compactness is used only on the original base to extract a
finite cover. Genuine normalization on the trivial bundle over the Spin total
space then proves vanishing of every original rank-four mod-two Thom square.
-/

public section
noncomputable section
open Bundle CategoryTheory Set TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability.OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (l : CechContinuousCochain (fun i => (U i : Set B)) (spinGroup (realCliffordForm 4 0)) 1)
  (hl : IsCechOneCocycle (fun i => (U i : Set B)) l)
  (hp : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set B)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (l a x) =
      transitionCochain U e he a x)

local notation "V₄" => Fin 4 → ℝ
local notation "G₄" => spinGroup (realCliffordForm 4 0)
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "T" => thomPair F E
local notation "ev" => spinFrameMap U hU e he l hl hp
local notation "hev" => spinFrameMap_mapsTo U hU e he l hl hp
local notation "t" => spinTrivialThomMap U hU e he l hl hp

/-- Every subset of an original normalized chart has the original Spin-frame
relative homology comparison through degree six. -/
theorem isIso_spinFrameMap_local_homology (i : ι) (W : Set B) (hW : W ⊆ U i)
    (k : Type) [CommRing k] [IsSemisimpleRing k] (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularHomologyMap
      (topPairPreimageMap ev hev ((π F E) ⁻¹' W)) (ModuleCat.of k k) n) := by
  let Rk := ModuleCat.of k k
  let f := TopPair.singularHomologyMap (topPairPreimageMap ev hev ((π F E) ⁻¹' W)) Rk n
  let b := TopPair.singularHomologyMap (vectorRestrictedPairIso U e he i W hW).hom Rk n
  let c := TopPair.singularHomologyMap
    (spinFrameRestrictedPairIso U hU e he l hl hp i W hW).hom Rk n
  let q := TopPair.singularHomologyMap
    (topPairNestedSubsetSnd (TopCat.of G₄) (TopCat.of W) (TopCat.of V₄) ({0}ᶜ : Set V₄)) Rk n
  have : IsIso b := Functor.map_isIso (SSetPair.homologyFunctor Rk n)
    (TopPair.toSSetPair.map (vectorRestrictedPairIso U e he i W hW).hom)
  have : IsIso c := Functor.map_isIso (SSetPair.homologyFunctor Rk n)
    (TopPair.toSSetPair.map (spinFrameRestrictedPairIso U hU e he l hl hp i W hW).hom)
  have : IsIso q := isIso_relativeHomology_spinFour_subsetThom k (TopCat.of W) V₄ n (by
    simpa using hn)
  have hsq : f ≫ b = c ≫ q := by
    erw [← TopPair.singularHomologyMap_comp, spinFrameRestrictedPairIso_square,
      TopPair.singularHomologyMap_comp]
  have : IsIso (f ≫ b) := by
    rw [hsq]
    exact (asIso c ≪≫ asIso q).isIso_hom
  exact IsIso.of_isIso_comp_right f b

/-- A finite subcover of original normalized charts suffices for the global
relative homology comparison, including when the original base is noncompact. -/
theorem isIso_spinThomMap_homology_of_finite_cover (s : Finset ι)
    (hs : ⋃ i ∈ s, (U i : Set B) = univ)
    (k : Type) [CommRing k] [IsSemisimpleRing k] (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularHomologyMap (spinThomMap U hU e he l hl hp)
      (ModuleCat.of k k) n) := by
  let p : TopCat.of (TotalSpace F E) ⟶ TopCat.of B :=
    TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩
  apply isIso_relativeHomologyMap_of_finite_baseCover (ModuleCat.of k k) ev hev p
    (fun i => (U i : Set B)) (fun i => (U i).isOpen) 6
      (s := s) (hcover := hs) (n := n) (hn := hn)
  intro i W _ hW q hq
  exact isIso_spinFrameMap_local_homology U hU e he l hl hp i W hW k q hq

variable [CompactSpace B]

/-- The original evaluation pair map is a relative homology isomorphism through
degree six; the finite cover is extracted from compactness of the original base. -/
theorem isIso_spinThomMap_homology (k : Type) [CommRing k] [IsSemisimpleRing k]
    (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularHomologyMap (spinThomMap U hU e he l hl hp) (ModuleCat.of k k) n) := by
  let p : TopCat.of (TotalSpace F E) ⟶ TopCat.of B :=
    TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩
  apply isIso_relativeHomologyMap_of_compact_baseCover (ModuleCat.of k k) ev hev p
    (fun i => (U i : Set B)) (fun i => (U i).isOpen) 6 (hcover := hU) (n := n) (hn := hn)
  intro i W _ hW q hq
  exact isIso_spinFrameMap_local_homology U hU e he l hl hp i W hW k q hq

/-- The same original pair map is a field cohomology isomorphism through degree six. -/
theorem isIso_spinThomMap_cohomology (K : Type) [Field K] (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (spinThomMap U hU e he l hl hp) n) := by
  have := isIso_spinThomMap_homology U hU e he l hl hp K n hn
  exact isIso_relativeCohomologyMap_of_homology_iso K (spinThomMap U hU e he l hl hp) n

/-- The genuine trivial-bundle Thom map retains the original field comparison. -/
theorem isIso_spinTrivialThomMap_cohomology (K : Type) [Field K] (n : ℕ) (hn : n ≤ 6) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) t n) := by
  let Rk := ModuleCat.of K K
  let C := TopPair.singularCohomologyFunctor Rk K Rk n
  have := isIso_spinThomMap_cohomology U hU e he l hl hp K n hn
  have : IsIso (TopPair.singularCohomologyMap (R := Rk) (k := K) (M := Rk)
      (spinTrivialThomProductIso U hU l hl).hom n) :=
    (C.mapIso (spinTrivialThomProductIso U hU l hl).op).isIso_hom
  rw [spinTrivialThomMap, TopPair.singularCohomologyMap_comp]
  infer_instance

include U hU e he l hl hp in
/-- A genuine Spin lift of the actual normalized chart transitions forces the
square of every original rank-four mod-two Thom class to vanish. -/
theorem relativeSqTwoFour_eq_zero_of_spinCocycle (hF : Module.finrank ℝ F = 4)
    (u : (T).singularCohomology R₂ (ZMod 2) R₂ (Module.finrank ℝ F))
    (hu : IsThomClass F E u) : relativeSqTwoFour T (hF ▸ u) = 0 := by
  have := isIso_spinTrivialThomMap_cohomology U hU e he l hl hp (ZMod 2) 6 le_rfl
  apply (asIso (TopPair.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂)
    t 6)).toLinearEquiv.injective
  change TopPair.singularCohomologyMap t 6 (relativeSqTwoFour T (hF ▸ u)) =
    TopPair.singularCohomologyMap t 6 0
  rw [map_zero]
  exact spinTrivialThomMap_square_zero U hU e he l hl hp hF u hu

include U hU e he l hl hp in
/-- In particular the original canonical rank-four Thom square vanishes under
a genuine Spin lift of its actual normalized chart transitions. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_zero_of_spinCocycle
    [VectorBundle ℝ F E] (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    relativeSqTwoFour T (hF ▸ modTwoThomClass F E) = 0 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  exact relativeSqTwoFour_eq_zero_of_spinCocycle U hU e he l hl hp hF
    (modTwoThomClass F E) (isThomClass_modTwoThomClass F E)

end Smoothability.OrientedMetricBundleChart
