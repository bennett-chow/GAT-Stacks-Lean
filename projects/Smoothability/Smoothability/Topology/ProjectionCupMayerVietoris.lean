/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ThomProjectionMayerVietoris
import all Smoothability.Topology.RelativeCupMayerVietoris
import all Smoothability.Topology.RelativeCohomologyMayerVietoris
import all TauCeti.AlgebraicTopology.Cohomology.MayerVietoris
public import Smoothability.Topology.SimplicialProjectionCup
public import Smoothability.Topology.RelativeCohomologyInjectivity
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import all Smoothability.Topology.RelativeCohomologyRestriction
import all TauCeti.AlgebraicTopology.SimplicialSet.Restrict

/-! # Projection cup on Mayer--Vietoris sequences

The connecting square is derived for the supplied class. The zero-degree engine uses
the three-lemma and actual relative H³ vanishing; the successor engine uses the five-lemma.
-/

public section
noncomputable section

section

open CategoryTheory Limits HomologicalComplex

namespace Smoothability.ThomProjectionMayerVietoris

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

/-- Projection cup by any degree-four relative cohomology class commutes with the
original Mayer--Vietoris connecting maps. Its overlap class is the actual restriction. -/
theorem relativeMayerVietoris_delta_projection_cup_four_class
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
    (q : ℕ) (u : simplicialPairCohomology Rₖ Rₖ P₄ 4)
    (a : ((B₁.chainComplex Rₖ).linearYonedaObj k Rₖ).homology q) :
    (shortExact_relativeMayerVietorisCochainSequence Rₖ Rₖ sqL sqR).δ
        (4 + q) (4 + (q + 1)) (by simp [Nat.add_assoc])
        (SimplicialRelativeCup.relativeCup k P₁ 4 q (4 + q) rfl
          (simplicialPairCohomologyMap Rₖ Rₖ (t ≫ r) 4 u)
          (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) π₁) q a)) =
      SimplicialRelativeCup.relativeCup k P₄ 4 (q + 1) (4 + (q + 1)) rfl u
        (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) π₄) (q + 1)
          (SSet.mayerVietorisCochainδ Rₖ k Rₖ sqB q (q + 1) rfl a)) := by
  obtain ⟨z, hz⟩ :=
    (RelativeCupMayerVietoris.relativeCochains k P₄).moduleCat_homologyπ_surjective 4 u
  have hz₁ :
      (RelativeCupMayerVietoris.relativeCochains k P₁).homologyπ 4
          (RelativeCupMayerVietoris.pullFour k (t ≫ r) z) =
        simplicialPairCohomologyMap Rₖ Rₖ (t ≫ r) 4 u := by
    have hn := ConcreteCategory.congr_hom
      (homologyπ_naturality (simplicialPairCochainMap Rₖ Rₖ (t ≫ r)) 4) z
    simpa only [ConcreteCategory.comp_apply, hz] using hn.symm
  have hδ := relativeMayerVietoris_delta_projection_cup_four k sqL sqR sqB
    π₁ π₂ π₃ π₄ ht hl hr hb q z a
  rw [hz₁, hz] at hδ
  exact hδ

end Smoothability.ThomProjectionMayerVietoris

end

section

open CategoryTheory Limits HomologicalComplex ComposableArrows Abelian
open Smoothability.SimplicialRelativeCup

namespace Smoothability.ThomProjectionMayerVietoris

variable (k : Type) [CommRing k]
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

local notation "Rₖ" => ModuleCat.of k k

variable (u : simplicialPairCohomology (ModuleCat.of k k) (ModuleCat.of k k) P₄ 4)

local notation "u₁" => simplicialPairCohomologyMap Rₖ Rₖ (t ≫ r) 4 u
local notation "u₂" => simplicialPairCohomologyMap Rₖ Rₖ r 4 u
local notation "u₃" => simplicialPairCohomologyMap Rₖ Rₖ b 4 u
local notation "Φ₁" => fun q : ℕ => projectionCup k P₁ π₁ 4 q (4 + q) rfl u₁
local notation "Φ₂" => fun q : ℕ => projectionCup k P₂ π₂ 4 q (4 + q) rfl u₂
local notation "Φ₃" => fun q : ℕ => projectionCup k P₃ π₃ 4 q (4 + q) rfl u₃
local notation "Φ₄" => fun q : ℕ => projectionCup k P₄ π₄ 4 q (4 + q) rfl u
local notation "baseTo" => SSet.mayerVietorisCochainToBiprod Rₖ k Rₖ rB bB
local notation "baseFrom" => SSet.mayerVietorisCochainFromBiprod Rₖ k Rₖ tB lB
local notation "relativeTo" => fun n : ℕ =>
  biprod.lift (simplicialPairCohomologyMap Rₖ Rₖ r n)
    (simplicialPairCohomologyMap Rₖ Rₖ b n)
local notation "relativeFrom" => fun n : ℕ =>
  biprod.desc (simplicialPairCohomologyMap Rₖ Rₖ t n)
    (-simplicialPairCohomologyMap Rₖ Rₖ l n)

include hr hb in
private theorem projectionCup_toBiprod (q : ℕ) :
    baseTo q ≫ biprod.map (Φ₂ q) (Φ₃ q) = Φ₄ q ≫ relativeTo (4 + q) := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst,
      SSet.mayerVietorisCochainToBiprod_fst_assoc]
    exact (projectionCup_naturality k r rB π₂ π₄ hr 4 q (4 + q) rfl u).symm
  · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd,
      SSet.mayerVietorisCochainToBiprod_snd_assoc]
    exact (projectionCup_naturality k b bB π₃ π₄ hb 4 q (4 + q) rfl u).symm

omit [Mono t.left] [Mono t.right] [Mono tB] in
include sqL sqR ht hl in
private theorem projectionCup_fromBiprod (q : ℕ) :
    baseFrom q ≫ Φ₁ q = biprod.map (Φ₂ q) (Φ₃ q) ≫ relativeFrom (4 + q) := by
  have hw : t ≫ r = l ≫ b := MorphismProperty.Arrow.Hom.ext sqL.w sqR.w
  have hut : simplicialPairCohomologyMap Rₖ Rₖ t 4 u₂ = u₁ := by
    rw [← ConcreteCategory.comp_apply, ← simplicialPairCohomologyMap_comp]
  have hul : simplicialPairCohomologyMap Rₖ Rₖ l 4 u₃ = u₁ := by
    rw [← ConcreteCategory.comp_apply, ← simplicialPairCohomologyMap_comp, ← hw]
  have hct : Φ₂ q ≫ simplicialPairCohomologyMap Rₖ Rₖ t (4 + q) =
      homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) tB) q ≫ Φ₁ q := by
    have hc := projectionCup_naturality k t tB π₁ π₂ ht 4 q (4 + q) rfl u₂
    change Φ₂ q ≫ simplicialPairCohomologyMap Rₖ Rₖ t (4 + q) =
      homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) tB) q ≫
        projectionCup k P₁ π₁ 4 q (4 + q) rfl
          (simplicialPairCohomologyMap Rₖ Rₖ t 4 u₂) at hc
    erw [hut] at hc
    exact hc
  have hcl : Φ₃ q ≫ simplicialPairCohomologyMap Rₖ Rₖ l (4 + q) =
      homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) lB) q ≫ Φ₁ q := by
    have hc := projectionCup_naturality k l lB π₁ π₃ hl 4 q (4 + q) rfl u₃
    change Φ₃ q ≫ simplicialPairCohomologyMap Rₖ Rₖ l (4 + q) =
      homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) lB) q ≫
        projectionCup k P₁ π₁ 4 q (4 + q) rfl
          (simplicialPairCohomologyMap Rₖ Rₖ l 4 u₃) at hc
    erw [hul] at hc
    exact hc
  apply biprod.hom_ext'
  · simpa [Category.assoc] using hct.symm
  · simpa [Category.assoc] using congrArg Neg.neg hcl.symm

include sqL sqR sqB ht hl hr hb in
/-- In degree zero, projection cup is an isomorphism on the union when it is an
isomorphism on both pieces and their overlap, and the actual relative overlap H³ vanishes. -/
theorem isIso_projectionCup_of_mayerVietoris_zero
    (h₁ : IsIso (Φ₁ 0)) (h₂ : IsIso (Φ₂ 0)) (h₃ : IsIso (Φ₃ 0))
    (hvan : Subsingleton (simplicialPairCohomology Rₖ Rₖ P₁ 3)) : IsIso (Φ₄ 0) := by
  have := h₁
  have := h₂
  have := h₃
  have hS := shortExact_relativeMayerVietorisCochainSequence Rₖ Rₖ sqL sqR
  let ψ : mk₂ (baseTo 0) (baseFrom 0) ⟶ mk₂ (relativeTo 4) (relativeFrom 4) :=
    homMk₂ (Φ₄ 0) (biprod.map (Φ₂ 0) (Φ₃ 0)) (Φ₁ 0)
      (projectionCup_toBiprod (k := k) (π₂ := π₂) (π₃ := π₃) (π₄ := π₄)
        (hr := hr) (hb := hb) (u := u) 0)
      (projectionCup_fromBiprod (k := k) (sqL := sqL) (sqR := sqR)
        (π₁ := π₁) (π₂ := π₂) (π₃ := π₃) (ht := ht) (hl := hl) (u := u) 0)
  have hBase : (mk₂ (baseTo 0) (baseFrom 0)).Exact :=
    (SSet.mayerVietorisCochain_exact₂ Rₖ k Rₖ sqB 0).exact_toComposableArrows
  have hRelative : (mk₂ (relativeTo 4) (relativeFrom 4)).Exact := by
    have he := (hS.biprod_homology_exact₂ 4).exact_toComposableArrows
    simp only [homologyMap_neg] at he
    exact he
  have hmRelative : Mono (relativeTo 4) :=
    mono_relativeMayerVietorisCohomology_restrictions Rₖ Rₖ sqL sqR 4 (by
      intro j hj
      have hj' : j = 3 := by omega
      subst j
      exact hvan)
  apply isIso_of_isIso_of_mono ψ hBase hRelative
    (SSet.mono_mayerVietorisCochainToBiprod_zero Rₖ k Rₖ sqB) hmRelative
  · change IsIso (biprod.map (Φ₂ 0) (Φ₃ 0))
    exact (biprod.mapIso (asIso (Φ₂ 0)) (asIso (Φ₃ 0))).isIso_hom
  · change Mono (Φ₁ 0)
    infer_instance

include sqL sqR sqB ht hl hr hb in
/-- In a positive base degree, the actual projection-cup map on the union is an
isomorphism if the piece and overlap maps are isomorphisms in that degree and its predecessor. -/
theorem isIso_projectionCup_of_mayerVietoris_succ (q : ℕ)
    (h₁q : IsIso (Φ₁ q)) (h₂q : IsIso (Φ₂ q)) (h₃q : IsIso (Φ₃ q))
    (h₁s : IsIso (Φ₁ (q + 1))) (h₂s : IsIso (Φ₂ (q + 1)))
    (h₃s : IsIso (Φ₃ (q + 1))) : IsIso (Φ₄ (q + 1)) := by
  have := h₁q
  have := h₂q
  have := h₃q
  have := h₁s
  have := h₂s
  have := h₃s
  have hS := shortExact_relativeMayerVietorisCochainSequence Rₖ Rₖ sqL sqR
  let δB := SSet.mayerVietorisCochainδ Rₖ k Rₖ sqB q (q + 1) rfl
  let δR := hS.δ (4 + q) (4 + (q + 1)) (by simp [Nat.add_assoc])
  have hδ : δB ≫ Φ₄ (q + 1) = Φ₁ q ≫ δR := by
    ext a
    exact (relativeMayerVietoris_delta_projection_cup_four_class k sqL sqR sqB
      π₁ π₂ π₃ π₄ ht hl hr hb q u a).symm
  let ψ : mk₄ (baseFrom q) δB (baseTo (q + 1)) (baseFrom (q + 1)) ⟶
      mk₄ (relativeFrom (4 + q)) δR
        (relativeTo (4 + (q + 1))) (relativeFrom (4 + (q + 1))) :=
    homMk₄ (biprod.map (Φ₂ q) (Φ₃ q)) (Φ₁ q) (Φ₄ (q + 1))
      (biprod.map (Φ₂ (q + 1)) (Φ₃ (q + 1))) (Φ₁ (q + 1))
      (projectionCup_fromBiprod (k := k) (sqL := sqL) (sqR := sqR)
        (π₁ := π₁) (π₂ := π₂) (π₃ := π₃) (ht := ht) (hl := hl) (u := u) q)
      hδ
      (projectionCup_toBiprod (k := k) (π₂ := π₂) (π₃ := π₃) (π₄ := π₄)
        (hr := hr) (hb := hb) (u := u) (q + 1))
      (projectionCup_fromBiprod (k := k) (sqL := sqL) (sqR := sqR)
        (π₁ := π₁) (π₂ := π₂) (π₃ := π₃) (ht := ht) (hl := hl) (u := u) (q + 1))
  have hBase : (mk₄ (baseFrom q) δB (baseTo (q + 1)) (baseFrom (q + 1))).Exact :=
    exact_of_δ₀
      (SSet.mayerVietorisCochain_exact₃ Rₖ k Rₖ sqB q (q + 1) rfl).exact_toComposableArrows
      (exact_of_δ₀
        (SSet.mayerVietorisCochain_exact₁ Rₖ k Rₖ sqB q (q + 1) rfl).exact_toComposableArrows
        (SSet.mayerVietorisCochain_exact₂ Rₖ k Rₖ sqB (q + 1)).exact_toComposableArrows)
  have hRelative : (mk₄ (relativeFrom (4 + q)) δR
      (relativeTo (4 + (q + 1))) (relativeFrom (4 + (q + 1)))).Exact := by
    refine exact_of_δ₀ ?_ (exact_of_δ₀ ?_ ?_)
    · have he := (hS.biprod_homology_exact₃ (4 + q) (4 + (q + 1))
          (by simp [Nat.add_assoc])).exact_toComposableArrows
      simp only [homologyMap_neg] at he
      exact he
    · exact (hS.biprod_homology_exact₁ (4 + q) (4 + (q + 1))
        (by simp [Nat.add_assoc])).exact_toComposableArrows
    · have he := (hS.biprod_homology_exact₂ (4 + (q + 1))).exact_toComposableArrows
      simp only [homologyMap_neg] at he
      exact he
  have : IsIso (biprod.map (Φ₂ q) (Φ₃ q)) :=
    (biprod.mapIso (asIso (Φ₂ q)) (asIso (Φ₃ q))).isIso_hom
  have : IsIso (biprod.map (Φ₂ (q + 1)) (Φ₃ (q + 1))) :=
    (biprod.mapIso (asIso (Φ₂ (q + 1))) (asIso (Φ₃ (q + 1)))).isIso_hom
  apply isIso_of_epi_of_isIso_of_isIso_of_mono hBase hRelative ψ
  · change Epi (biprod.map (Φ₂ q) (Φ₃ q))
    infer_instance
  · change IsIso (Φ₁ q)
    infer_instance
  · change IsIso (biprod.map (Φ₂ (q + 1)) (Φ₃ (q + 1)))
    infer_instance
  · change Mono (Φ₁ (q + 1))
    infer_instance

end Smoothability.ThomProjectionMayerVietoris

end

section

open CategoryTheory Limits
open Smoothability.SimplicialRelativeCup

namespace Smoothability.ThomProjectionMayerVietoris

variable (k : Type) [CommRing k] (P : SSetPair.{0}) {B : SSet.{0}}
  (π : P.right ⟶ B) {S₁ S₂ S₃ S₄ : B.Subcomplex}
  (sq : SSet.Subcomplex.BicartSq S₁ S₂ S₃ S₄)
  (u : simplicialPairCohomology (ModuleCat.of k k) (ModuleCat.of k k) P 4)

local notation "Rₖ" => ModuleCat.of k k
local notation "cupOn" => fun (S : B.Subcomplex) (q : ℕ) =>
  projectionCup k (P.restrict (SSet.Subcomplex.preimage S π))
    (SSet.Subcomplex.fromPreimage S π) 4 q (4 + q) rfl
    (simplicialPairCohomologyMap Rₖ Rₖ (P.restrictι (SSet.Subcomplex.preimage S π)) 4 u)

include sq in
/-- Projection cup on the union preimage is an isomorphism in every degree through `n`
if it is so on both piece preimages and the overlap, and relative overlap H³ vanishes. -/
theorem isIso_projectionCup_preimage_of_bicartSq (n : ℕ)
    (h₁ : ∀ q ≤ n, IsIso (cupOn S₁ q))
    (h₂ : ∀ q ≤ n, IsIso (cupOn S₂ q))
    (h₃ : ∀ q ≤ n, IsIso (cupOn S₃ q))
    (hvan : Subsingleton
      (simplicialPairCohomology Rₖ Rₖ (P.restrict (S₁.preimage π)) 3)) :
    ∀ q ≤ n, IsIso (cupOn S₄ q) := by
  let sqP : SSet.Subcomplex.BicartSq (S₁.preimage π) (S₂.preimage π)
      (S₃.preimage π) (S₄.preimage π) := {
    sup_eq := by rw [← SSet.Subcomplex.preimage_max, sq.sup_eq]
    inf_eq := by rw [← SSet.Subcomplex.preimage_min, sq.inf_eq] }
  let tP := simplicialPairRestrictionMap P sqP.le₁₂
  let lP := simplicialPairRestrictionMap P sqP.le₁₃
  let rP := simplicialPairRestrictionMap P sqP.le₂₄
  let bP := simplicialPairRestrictionMap P sqP.le₃₄
  let u₄ := simplicialPairCohomologyMap Rₖ Rₖ (P.restrictι (S₄.preimage π)) 4 u
  have ht : tP.right ≫ S₂.fromPreimage π =
      S₁.fromPreimage π ≫ SSet.Subcomplex.homOfLE sq.le₁₂ := by
    change SSet.Subcomplex.homOfLE sqP.le₁₂ ≫ S₂.fromPreimage π = _
    exact SSet.Subcomplex.fromPreimage_naturality π sq.le₁₂
  have hl : lP.right ≫ S₃.fromPreimage π =
      S₁.fromPreimage π ≫ SSet.Subcomplex.homOfLE sq.le₁₃ := by
    change SSet.Subcomplex.homOfLE sqP.le₁₃ ≫ S₃.fromPreimage π = _
    exact SSet.Subcomplex.fromPreimage_naturality π sq.le₁₃
  have hr : rP.right ≫ S₄.fromPreimage π =
      S₂.fromPreimage π ≫ SSet.Subcomplex.homOfLE sq.le₂₄ := by
    change SSet.Subcomplex.homOfLE sqP.le₂₄ ≫ S₄.fromPreimage π = _
    exact SSet.Subcomplex.fromPreimage_naturality π sq.le₂₄
  have hb : bP.right ≫ S₄.fromPreimage π =
      S₃.fromPreimage π ≫ SSet.Subcomplex.homOfLE sq.le₃₄ := by
    change SSet.Subcomplex.homOfLE sqP.le₃₄ ≫ S₄.fromPreimage π = _
    exact SSet.Subcomplex.fromPreimage_naturality π sq.le₃₄
  have hu₂ : simplicialPairCohomologyMap Rₖ Rₖ rP 4 u₄ =
      simplicialPairCohomologyMap Rₖ Rₖ (P.restrictι (S₂.preimage π)) 4 u := by
    dsimp only [rP, u₄]
    rw [← ConcreteCategory.comp_apply, ← simplicialPairCohomologyMap_comp,
      simplicialPairRestrictionMap_comp]
  have hu₃ : simplicialPairCohomologyMap Rₖ Rₖ bP 4 u₄ =
      simplicialPairCohomologyMap Rₖ Rₖ (P.restrictι (S₃.preimage π)) 4 u := by
    dsimp only [bP, u₄]
    rw [← ConcreteCategory.comp_apply, ← simplicialPairCohomologyMap_comp,
      simplicialPairRestrictionMap_comp]
  have hu₁ : simplicialPairCohomologyMap Rₖ Rₖ (tP ≫ rP) 4 u₄ =
      simplicialPairCohomologyMap Rₖ Rₖ (P.restrictι (S₁.preimage π)) 4 u := by
    rw [simplicialPairCohomologyMap_comp, ConcreteCategory.comp_apply, hu₂]
    dsimp only [tP]
    rw [← ConcreteCategory.comp_apply, ← simplicialPairCohomologyMap_comp,
      simplicialPairRestrictionMap_comp]
  intro q hq
  cases q with
  | zero =>
    apply isIso_projectionCup_of_mayerVietoris_zero k
      (simplicialPairRestriction_isPushout_left P sqP)
      (simplicialPairRestriction_isPushout_right P sqP) sq.isPushout
      (S₁.fromPreimage π) (S₂.fromPreimage π) (S₃.fromPreimage π) (S₄.fromPreimage π)
      ht hl hr hb u₄
    · rw [hu₁]
      exact h₁ 0 hq
    · rw [hu₂]
      exact h₂ 0 hq
    · rw [hu₃]
      exact h₃ 0 hq
    · exact hvan
  | succ q =>
    apply isIso_projectionCup_of_mayerVietoris_succ k
      (simplicialPairRestriction_isPushout_left P sqP)
      (simplicialPairRestriction_isPushout_right P sqP) sq.isPushout
      (S₁.fromPreimage π) (S₂.fromPreimage π) (S₃.fromPreimage π) (S₄.fromPreimage π)
      ht hl hr hb u₄ q
    · rw [hu₁]
      exact h₁ q (by omega)
    · rw [hu₂]
      exact h₂ q (by omega)
    · rw [hu₃]
      exact h₃ q (by omega)
    · rw [hu₁]
      exact h₁ (q + 1) hq
    · rw [hu₂]
      exact h₂ (q + 1) hq
    · rw [hu₃]
      exact h₃ (q + 1) hq

end Smoothability.ThomProjectionMayerVietoris

end
