/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyOpenCover
/-! # Original maps between topological restrictions and restricted singular pairs. -/
public section
open CategoryTheory Limits
noncomputable section
universe w
namespace Smoothability

/-- Range comparisons commute with a genuine square of maps of simplicial pairs. -/
theorem simplicialPairRangeMap_map_naturality {P P' Q Q' : SSetPair.{w}}
    (f : P ⟶ Q) (g : P' ⟶ Q') (i : P ⟶ P') (j : Q ⟶ Q')
    (h : i ≫ g = f ≫ j)
    (hR : SSet.Subcomplex.range f.right ≤ (SSet.Subcomplex.range g.right).preimage j.right) :
    simplicialPairRangeMap f ≫ SSetPair.restrictMap j hR = i ≫ simplicialPairRangeMap g := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext n x
    apply Subtype.ext
    change ((SSetPair.restrictMap j hR).left.app n
      ((simplicialPairRangeMap f).left.app n x)).val =
        ((simplicialPairRangeMap g).left.app n (i.left.app n x)).val
    rw [SSetPair.restrictMap_left_app_coe]
    change j.left.app n (f.left.app n x) = g.left.app n (i.left.app n x)
    have hh := congrArg (fun a => a.left) h
    simp only [MorphismProperty.Comma.comp_left] at hh
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hh n) x).symm
  · ext n x
    apply Subtype.ext
    change ((SSetPair.restrictMap j hR).right.app n
      ((simplicialPairRangeMap f).right.app n x)).val =
        ((simplicialPairRangeMap g).right.app n (i.right.app n x)).val
    rw [SSetPair.restrictMap_right_app_coe]
    change j.right.app n (f.right.app n x) = g.right.app n (i.right.app n x)
    have hh := congrArg (fun a => a.right) h
    simp only [MorphismProperty.Comma.comp_right] at hh
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hh n) x).symm

variable {X Y : TopCat.{w}} {A U : Set X} {B V : Set Y}
    (g : X ⟶ Y) (hA : Set.MapsTo g A B) (hU : Set.MapsTo g U V)

include hU in
/-- Singular simplices carried from U into V give the actual map of ambient subcomplexes. -/
theorem singularInterPairSubcomplex_mapsTo :
    singularInterPairSubcomplex A U ≤
      (singularInterPairSubcomplex B V).preimage
        (TopPair.toSSetPair.map (TopPair.ofSubsetMap g hA)).right := by
  intro n σ hσ
  apply (mem_singularInterPairSubcomplex_iff B V n _).mpr
  change Set.range (Y.toSSetObjEquiv n ((TopCat.toSSet.map
    (TopPair.Hom.fst (TopPair.ofSubsetMap g hA))).app n σ)) ⊆ V
  rw [TopPair.ofSubsetMap_fst]
  change Set.range (Y.toSSetObjEquiv n
    ((TopCat.toSSet.map g).app n (show (TopCat.toSSet.obj X).obj n from σ))) ⊆ V
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  rintro _ ⟨x, rfl⟩
  exact hU ((mem_singularInterPairSubcomplex_iff A U n σ).mp hσ ⟨x, rfl⟩)

/-- The range comparison retains the original topological restriction of a continuous map. -/
theorem singularInterPairRangeMap_map_naturality :
    singularInterPairRangeMap A U ≫
      SSetPair.restrictMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap g hA))
        (singularInterPairSubcomplex_mapsTo g hA hU) =
    TopPair.toSSetPair.map (TopPair.interPairMap g hU hA) ≫
      singularInterPairRangeMap B V := by
  apply simplicialPairRangeMap_map_naturality
  rw [← Functor.map_comp, ← Functor.map_comp, TopPair.interPairMap_comp_excisionMap]

/-- A topological restriction homology isomorphism stays an isomorphism on the actual
restricted singular pairs; the range comparisons are genuine pair isomorphisms. -/
theorem isIso_singularInterPair_restrictMap {k : Type w} [CommRing k]
    (R : ModuleCat.{w} k) (n : ℕ)
    [IsIso (TopPair.singularHomologyMap (TopPair.interPairMap g hU hA) R n)] :
    IsIso (SSetPair.homologyMap
      (SSetPair.restrictMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap g hA))
        (singularInterPairSubcomplex_mapsTo g hA hU)) R n) := by
  let a := SSetPair.homologyMap (singularInterPairRangeMap A U) R n
  let b := SSetPair.homologyMap (singularInterPairRangeMap B V) R n
  let f := SSetPair.homologyMap
    (SSetPair.restrictMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap g hA))
      (singularInterPairSubcomplex_mapsTo g hA hU)) R n
  have : IsIso a := Functor.map_isIso (SSetPair.homologyFunctor R n) _
  have : IsIso b := Functor.map_isIso (SSetPair.homologyFunctor R n) _
  have he : a ≫ f =
      TopPair.singularHomologyMap (TopPair.interPairMap g hU hA) R n ≫ b := by
    rw [← SSetPair.homologyMap_comp, singularInterPairRangeMap_map_naturality,
      SSetPair.homologyMap_comp]
  have : IsIso (a ≫ f) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left a f
end Smoothability
