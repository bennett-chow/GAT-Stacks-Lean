/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeRestrictionComparison
public import Smoothability.Topology.SingularRestrictionMap
/-! # Low-degree homology comparison on original topological pairs from two open covers. -/
public section
open CategoryTheory Limits
noncomputable section
universe w
namespace Smoothability
variable {k : Type w} [CommRing k] (R : ModuleCat.{w} k)
  {X Y : TopCat.{w}} {A U V : Set X} {B U' V' : Set Y}
  (g : X ⟶ Y) (hA : Set.MapsTo g A B)
  (hU : Set.MapsTo g U U') (hV : Set.MapsTo g V V')

theorem isIso_relativeHomologyMap_of_openCover
    (oU : IsOpen U) (oV : IsOpen V) (cov : U ∪ V = Set.univ)
    (oU' : IsOpen U') (oV' : IsOpen V') (cov' : U' ∪ V' = Set.univ) (n : ℕ)
    (hiU : ∀ q ≤ n, IsIso (TopPair.singularHomologyMap (TopPair.interPairMap g hU hA) R q))
    (hiV : ∀ q ≤ n, IsIso (TopPair.singularHomologyMap (TopPair.interPairMap g hV hA) R q))
    (hiI : ∀ q ≤ n, IsIso (TopPair.singularHomologyMap
      (TopPair.interPairMap g (show Set.MapsTo g (U ∩ V) (U' ∩ V') from
        fun _ hx => ⟨hU hx.1, hV hx.2⟩) hA) R q)) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hA) R n) := by
  let P := TopPair.toSSetPair.obj (TopPair.ofSubset A)
  let Q := TopPair.toSSetPair.obj (TopPair.ofSubset B)
  let f := TopPair.toSSetPair.map (TopPair.ofSubsetMap g hA)
  let sqP := singularInterPairSubcomplex_bicart A U V
  let sqQ := singularInterPairSubcomplex_bicart B U' V'
  let h₂ := singularInterPairSubcomplex_mapsTo g hA hU
  let h₃ := singularInterPairSubcomplex_mapsTo g hA hV
  let h₁ := singularInterPairSubcomplex_mapsTo g hA
    (show Set.MapsTo g (U ∩ V) (U' ∩ V') from
      fun _ hx => ⟨hU hx.1, hV hx.2⟩)
  have h₄ : (TopPair.ofSubset A).smallSingularSubcomplex ![U, V] ≤
      ((TopPair.ofSubset B).smallSingularSubcomplex ![U', V']).preimage f.right := by
    rw [← sqP.sup_eq, ← sqQ.sup_eq]
    exact sup_le
      (h₂.trans (SSet.Subcomplex.preimage_monotone f.right le_sup_left))
      (h₃.trans (SSet.Subcomplex.preimage_monotone f.right le_sup_right))
  have hi : IsIso (SSetPair.homologyMap (SSetPair.restrictMap f h₄) R n) := by
    apply isIso_relativeHomology_restrict_union R f sqP sqQ h₁ h₂ h₃ h₄ n
    · intro q hq
      have := hiI q hq
      exact isIso_singularInterPair_restrictMap g hA _ R q
    · intro q hq
      have := hiU q hq
      exact isIso_singularInterPair_restrictMap g hA hU R q
    · intro q hq
      have := hiV q hq
      exact isIso_singularInterPair_restrictMap g hA hV R q
  let a := SSetPair.homologyMap
    (P.restrictι ((TopPair.ofSubset A).smallSingularSubcomplex ![U, V])) R n
  let b := SSetPair.homologyMap
    (Q.restrictι ((TopPair.ofSubset B).smallSingularSubcomplex ![U', V'])) R n
  have : IsIso a := TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex R
    (TopPair.ofSubset A) ![U, V] (TauCeti.isOpen_vecCons oU oV) (by
      change (⋃ i : Fin 2, (![U, V] i : Set X)) = Set.univ
      rw [TauCeti.iUnion_vecCons]
      exact cov) n
  have : IsIso b := TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex R
    (TopPair.ofSubset B) ![U', V'] (TauCeti.isOpen_vecCons oU' oV') (by
      change (⋃ i : Fin 2, (![U', V'] i : Set Y)) = Set.univ
      rw [TauCeti.iUnion_vecCons]
      exact cov') n
  have he : SSetPair.homologyMap (SSetPair.restrictMap f h₄) R n ≫ b =
      a ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap g hA) R n := by
    rw [← SSetPair.homologyMap_comp, SSetPair.restrictMap_comp_restrictι,
      SSetPair.homologyMap_comp]
  have : IsIso (a ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap g hA) R n) := by
    rw [← he]
    infer_instance
  exact IsIso.of_isIso_comp_left a _
end Smoothability
