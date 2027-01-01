/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.RelativeHomologyOpenCoverComparison
public import Smoothability.Topology.RelativeMapRestriction
/-! # Low-degree comparison on unions of original topological restrictions. -/
public section
open CategoryTheory Set
noncomputable section
universe w
namespace Smoothability
variable {k : Type w} [CommRing k] (R : ModuleCat.{w} k)
  {X Y : TopCat.{w}} (g : X ⟶ Y) {A : Set X} {B : Set Y} (hA : MapsTo g A B)

theorem isIso_relativeHomology_preimageMap_union {U V : Set Y}
    (oU : IsOpen U) (oV : IsOpen V) (n : ℕ)
    (hiU : ∀ q ≤ n, IsIso (TopPair.singularHomologyMap (topPairPreimageMap g hA U) R q))
    (hiV : ∀ q ≤ n, IsIso (TopPair.singularHomologyMap (topPairPreimageMap g hA V) R q))
    (hiI : ∀ q ≤ n, IsIso (TopPair.singularHomologyMap
      (topPairPreimageMap g hA (U ∩ V)) R q)) :
    IsIso (TopPair.singularHomologyMap (topPairPreimageMap g hA (U ∪ V)) R n) := by
  let W := U ∪ V
  let f := topCatPreimageMap g W
  let U' : Set (TopCat.of W) := Subtype.val ⁻¹' U
  let V' : Set (TopCat.of W) := Subtype.val ⁻¹' V
  have hcov : U' ∪ V' = univ := by
    ext y
    exact iff_true_intro y.property
  have hcovX : f ⁻¹' U' ∪ f ⁻¹' V' = univ := by
    rw [← preimage_union, hcov, preimage_univ]
  rw [topPairPreimageMap_eq_ofSubsetMap]
  apply isIso_relativeHomologyMap_of_openCover R f (topCatPreimageMap_mapsTo g hA W)
    (U := f ⁻¹' U') (V := f ⁻¹' V') (U' := U') (V' := V')
    (fun _ hx => hx) (fun _ hx => hx)
    ((oU.preimage continuous_subtype_val).preimage f.hom.continuous)
    ((oV.preimage continuous_subtype_val).preimage f.hom.continuous) hcovX
    (oU.preimage continuous_subtype_val) (oV.preimage continuous_subtype_val) hcov n
  · intro q hq
    have := hiU q hq
    exact isIso_relativeHomology_preimageMap_nested g R hA subset_union_left q
  · intro q hq
    have := hiV q hq
    exact isIso_relativeHomology_preimageMap_nested g R hA subset_union_right q
  · intro q hq
    have := hiI q hq
    exact isIso_relativeHomology_preimageMap_nested g R hA
      (inter_subset_left.trans subset_union_left : U ∩ V ⊆ U ∪ V) q
end Smoothability
