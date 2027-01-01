/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFrameEvaluation
public import Smoothability.Topology.BaseChartRestriction
public import Smoothability.Topology.SpinFourFrameProduct
public import Smoothability.Topology.RelativeMapRestriction
public import Smoothability.Topology.RelativeProductSubset

/-! # Original local pair square for evaluation of a lifted normalized chart cocycle

For every subset of a supplied chart domain, the actual evaluation map is the
actual product projection in explicit original coordinates. No openness or
nonemptiness of the subset is needed.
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
  (i : ι) (W : Set B) (hW : W ⊆ U i)

local notation "V₄" => Fin 4 → ℝ
local notation "G₄" => spinGroup (realCliffordForm 4 0)
local notation "L" => cechCocycleBundleCore U l hl hU
local notation "ev" => spinFrameMap U hU e he l hl hp
local notation "hev" => spinFrameMap_mapsTo U hU e he l hl hp

/-- The original normalized vector chart restricted over an arbitrary subset. -/
@[expose] def vectorRestrictedHomeomorph : (π F E) ⁻¹' W ≃ₜ W × V₄ :=
  ((e i).chart.preimageHomeomorph (hW.trans (he i))).trans
    ((Homeomorph.refl W).prodCongr (e i).model.toHomeomorph)

/-- The restricted target coordinates retain the actual original fibre vector. -/
theorem vectorRestrictedHomeomorph_apply (p : (π F E) ⁻¹' W) :
    vectorRestrictedHomeomorph U e he i W hW p =
      (⟨p.val.proj, p.property⟩, (e i).coordinates p.val.proj (he i (hW p.property)) p.val.2) := by
  change ((Homeomorph.refl W).prodCongr (e i).model.toHomeomorph)
    ((e i).chart.preimageHomeomorph (hW.trans (he i)) p) = _
  rw [Trivialization.preimageHomeomorph_apply]
  apply Prod.ext
  · rfl
  · exact congrArg (e i).model ((e i).chart.continuousLinearEquivAt_apply' (R := ℝ)
      p.val ((e i).chart.mem_source.mpr (he i (hW p.property)))).symm

/-- Original nonzero vectors are exactly the nonzero normalized target coordinates. -/
theorem vectorRestrictedHomeomorph_nonzero (p : (π F E) ⁻¹' W) :
    (vectorRestrictedHomeomorph U e he i W hW p).2 ≠ 0 ↔ p.val.2 ≠ 0 := by
  rw [vectorRestrictedHomeomorph_apply]
  exact ((e i).coordinates p.val.proj (he i (hW p.property))).map_ne_zero_iff

/-- The original restricted vector pair in its actual normalized coordinates. -/
@[expose] def vectorRestrictedPairIso :
    TopPair.interPair (X := TopCat.of (TotalSpace F E)) ((π F E) ⁻¹' W)
      (zeroSectionCompl F E) ≅
      TopPair.ofSubset (X := TopCat.of (W × V₄)) (Prod.snd ⁻¹' ({0}ᶜ : Set V₄)) :=
  TopPair.ofSubsetIso (vectorRestrictedHomeomorph U e he i W hW) (fun p => by
    have hz : p.val ∈ zeroSectionCompl F E ↔ p.val.2 ≠ 0 := mem_zeroSectionCompl
    exact hz.trans (vectorRestrictedHomeomorph_nonzero U e he i W hW p).symm)

/-- The target pair map is the original restricted homeomorphism. -/
theorem vectorRestrictedPairIso_hom_fst_apply (p : (π F E) ⁻¹' W) :
    TopPair.Hom.fst (vectorRestrictedPairIso U e he i W hW).hom p =
      vectorRestrictedHomeomorph U e he i W hW p := by
  unfold vectorRestrictedPairIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The actual principal Spin chart restricted over an arbitrary base subset. -/
@[expose] def spinRestrictedHomeomorph :
    {p : (L).TotalSpace // p.proj ∈ W} ≃ₜ W × G₄ :=
  ((L).localTriv i).preimageHomeomorph (by
    rw [← (L).baseSet_at, cechCocycleBundleCore_baseSet]
    exact hW)

/-- Restriction keeps the exact local Spin coordinate. -/
theorem spinRestrictedHomeomorph_apply (p : {p : (L).TotalSpace // p.proj ∈ W}) :
    spinRestrictedHomeomorph U hU l hl i W hW p =
      (⟨p.val.proj, p.property⟩, ((L).localTriv i p.val).2) :=
  Trivialization.preimageHomeomorph_apply _ _ _

/-- Source coordinates include the actual Spin action on the vector coordinate. -/
@[expose] def spinFrameRestrictedHomeomorph :
    {p : (L).TotalSpace × V₄ // p.1.proj ∈ W} ≃ₜ G₄ × (W × V₄) :=
  (prodPreimageHomeomorph (fun p : (L).TotalSpace => p.proj) W).trans
    (((spinRestrictedHomeomorph U hU l hl i W hW).prodCongr (Homeomorph.refl V₄)).trans
      (spinFourFrameProductHomeomorph W))

/-- The restricted source formula retains its original Spin point and vector. -/
theorem spinFrameRestrictedHomeomorph_apply
    (p : {p : (L).TotalSpace × V₄ // p.1.proj ∈ W}) :
    spinFrameRestrictedHomeomorph U hU l hl i W hW p =
      (((L).localTriv i p.val.1).2,
        (⟨p.val.1.proj, p.property⟩, ((L).localTriv i p.val.1).2 • p.val.2)) := by
  change spinFourFrameProductHomeomorph W
    (spinRestrictedHomeomorph U hU l hl i W hW ⟨p.val.1, p.property⟩, p.val.2) = _
  rw [spinRestrictedHomeomorph_apply]
  rfl

/-- Source coordinate change preserves and reflects the actual nonzero-vector condition. -/
theorem spinFrameRestrictedHomeomorph_nonzero
    (p : {p : (L).TotalSpace × V₄ // p.1.proj ∈ W}) :
    (spinFrameRestrictedHomeomorph U hU l hl i W hW p).2.2 ≠ 0 ↔ p.val.2 ≠ 0 := by
  change (spinFourFrameProductHomeomorph W
    (spinRestrictedHomeomorph U hU l hl i W hW ⟨p.val.1, p.property⟩, p.val.2)).2.2 ≠ 0 ↔ _
  exact spinFourFrameProductHomeomorph_nonzero W _

/-- In the actual restricted charts, frame evaluation is exactly the projection. -/
theorem spinFrameMap_local_coordinates
    (p : {p : (L).TotalSpace × V₄ // p.1.proj ∈ W}) :
    vectorRestrictedHomeomorph U e he i W hW ⟨ev p.val, p.property⟩ =
      (spinFrameRestrictedHomeomorph U hU l hl i W hW p).2 := by
  rw [vectorRestrictedHomeomorph_apply, spinFrameRestrictedHomeomorph_apply]
  apply Prod.ext
  · rfl
  · exact spinFrame_coordinates U hU e he l hl hp i p.val.1 (hW p.property) p.val.2

/-- The actual restricted evaluation source pair, including its actual Spin action. -/
@[expose] def spinFrameRestrictedPairIso :
    TopPair.interPair (X := TopCat.of ((L).TotalSpace × V₄))
      (ev ⁻¹' ((π F E) ⁻¹' W)) {p | p.2 ≠ 0} ≅
      TopPair.ofSubset (X := TopCat.of (G₄ × (W × V₄))) {p | p.2.2 ∈ ({0}ᶜ : Set V₄)} :=
  TopPair.ofSubsetIso (spinFrameRestrictedHomeomorph U hU l hl i W hW)
    (fun p => (spinFrameRestrictedHomeomorph_nonzero U hU l hl i W hW p).symm)

/-- The source pair map is the displayed original restricted homeomorphism. -/
theorem spinFrameRestrictedPairIso_hom_fst_apply
    (p : {p : (L).TotalSpace × V₄ // p.1.proj ∈ W}) :
    TopPair.Hom.fst (spinFrameRestrictedPairIso U hU e he l hl hp i W hW).hom p =
      spinFrameRestrictedHomeomorph U hU l hl i W hW p := by
  unfold spinFrameRestrictedPairIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The original restricted map of pairs is the original product projection in
the explicitly constructed source and target charts, for every subset W. -/
theorem spinFrameRestrictedPairIso_square :
    topPairPreimageMap ev hev ((π F E) ⁻¹' W) ≫
        (vectorRestrictedPairIso U e he i W hW).hom =
      (spinFrameRestrictedPairIso U hU e he l hl hp i W hW).hom ≫
        topPairNestedSubsetSnd (TopCat.of G₄) (TopCat.of W) (TopCat.of V₄) ({0}ᶜ : Set V₄) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  change TopPair.Hom.fst (vectorRestrictedPairIso U e he i W hW).hom
      (TopPair.Hom.fst (topPairPreimageMap ev hev ((π F E) ⁻¹' W)) p) =
    TopPair.Hom.fst
      (topPairNestedSubsetSnd (TopCat.of G₄) (TopCat.of W) (TopCat.of V₄) ({0}ᶜ : Set V₄))
      (TopPair.Hom.fst (spinFrameRestrictedPairIso U hU e he l hl hp i W hW).hom p)
  erw [vectorRestrictedPairIso_hom_fst_apply,
    spinFrameRestrictedPairIso_hom_fst_apply, topPairPreimageMap_fst]
  unfold topPairNestedSubsetSnd
  erw [TopPair.ofSubsetMap_fst_apply]
  exact spinFrameMap_local_coordinates U hU e he l hl hp i W hW p

end Smoothability.OrientedMetricBundleChart
