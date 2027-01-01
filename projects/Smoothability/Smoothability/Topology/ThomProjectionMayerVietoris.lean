/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCupMayerVietoris
public import Smoothability.Topology.RelativeCohomologyOpenCover
import all TauCeti.AlgebraicTopology.Cohomology.MayerVietoris

/-! # Projection cup and actual small-cover Mayer--Vietoris

The first two statements identify the actual
ambient subcomplex under a continuous projection and its inclusion squares.
The final statement composes existing projection naturality with the accepted
degree-four cup connecting-map theorem.
-/

public section
noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti.ChainComplex

namespace SSet.Subcomplex

/-- The actual preimage projection commutes with inclusions of ambient subcomplexes. -/
theorem fromPreimage_naturality {X Y : SSet.{0}} (π : X ⟶ Y)
    {S T : Y.Subcomplex} (h : S ≤ T) :
    SSet.Subcomplex.homOfLE (SSet.Subcomplex.preimage_monotone π h) ≫
        T.fromPreimage π =
      S.fromPreimage π ≫ SSet.Subcomplex.homOfLE h := by
  ext n σ
  rfl

end SSet.Subcomplex

namespace Smoothability.ThomProjectionMayerVietoris

/-- Singular simplices lying over a base subset are precisely the simplicial preimage
of its original singular image. The removed subset affects no ambient simplex. -/
theorem singularInterPairSubcomplex_preimage
    {E B : TopCat.{0}} (A : Set E) (π : E ⟶ B) (U : Set B) :
    singularInterPairSubcomplex A (π ⁻¹' U) =
      (SSet.Subcomplex.range
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))).preimage
          (TopCat.toSSet.map π) := by
  ext n σ
  change (TopCat.toSSet.obj E).obj n at σ
  change (σ ∈ (singularInterPairSubcomplex A (π ⁻¹' U)).obj n) ↔
    (TopCat.toSSet.map π).app n σ ∈
      (SSet.Subcomplex.range
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))).obj n
  erw [mem_singularInterPairSubcomplex_iff, TopCat.mem_range_toSSet_subtypeVal_iff]
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp,
    Set.range_comp, Set.image_subset_iff]

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

/-- Projection cup commutes with the actual relative connecting map. The projection
is only a map of ambient squares; it is not required to map the removed subspace
to the empty pair. All four square equalities are geometric map naturality. -/
theorem relativeMayerVietoris_delta_projection_cup_four
    {P₁ P₂ P₃ P₄ : SSetPair.{0}}
    {t : P₁ ⟶ P₂} {l : P₁ ⟶ P₃} {r : P₂ ⟶ P₄} {b : P₃ ⟶ P₄}
    (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
    (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right]
    {B₁ B₂ B₃ B₄ : SSet.{0}}
    {tB : B₁ ⟶ B₂} {lB : B₁ ⟶ B₃} {rB : B₂ ⟶ B₄} {bB : B₃ ⟶ B₄}
    (sqB : IsPushout tB lB rB bB) [Mono tB]
    (π₁ : P₁.right ⟶ B₁) (π₂ : P₂.right ⟶ B₂)
    (π₃ : P₃.right ⟶ B₃) (π₄ : P₄.right ⟶ B₄)
    (ht : t.right ≫ π₂ = π₁ ≫ tB) (hl : l.right ≫ π₃ = π₁ ≫ lB)
    (hr : r.right ≫ π₄ = π₂ ≫ rB) (hb : b.right ≫ π₄ = π₃ ≫ bB)
    (q : ℕ) (u : (RelativeCupMayerVietoris.relativeCochains k P₄).cycles 4)
    (a : ((B₁.chainComplex Rₖ).linearYonedaObj k Rₖ).homology q) :
    (shortExact_relativeMayerVietorisCochainSequence Rₖ Rₖ sqL sqR).δ
        (4 + q) (4 + (q + 1)) (by simp [Nat.add_assoc])
        (SimplicialRelativeCup.relativeCup k P₁ 4 q (4 + q) rfl
          ((RelativeCupMayerVietoris.relativeCochains k P₁).homologyπ 4
            (RelativeCupMayerVietoris.pullFour k (t ≫ r) u))
          (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) π₁) q a)) =
      SimplicialRelativeCup.relativeCup k P₄ 4 (q + 1) (4 + (q + 1)) rfl
        ((RelativeCupMayerVietoris.relativeCochains k P₄).homologyπ 4 u)
        (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) π₄) (q + 1)
          (SSet.mayerVietorisCochainδ Rₖ k Rₖ sqB q (q + 1) rfl a)) := by
  have hπ := ConcreteCategory.congr_hom
    (SSet.mayerVietorisCochainδ_naturality Rₖ k Rₖ
      π₁ π₂ π₃ π₄ sqR sqB ht hl hr hb q (q + 1) rfl) a
  simp only [SSet.mayerVietorisCochainδ, ConcreteCategory.comp_apply] at hπ
  have hcup := RelativeCupMayerVietoris.relativeMayerVietoris_delta_cup_four
    k sqL sqR q u
      (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) π₁) q a)
  exact hcup.trans (congrArg
    (SimplicialRelativeCup.relativeCup k P₄ 4 (q + 1) (4 + (q + 1)) rfl
      ((RelativeCupMayerVietoris.relativeCochains k P₄).homologyπ 4 u)) hπ.symm)

end Smoothability.ThomProjectionMayerVietoris
