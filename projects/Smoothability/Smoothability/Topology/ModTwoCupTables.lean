/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCochainFaces
/-! # The finite cup-i tables needed for the degree-four Steenrod square

These are the bidegree components of Medina-Mardones, *New formulas for cup-i products
and fast computation of Steenrod squares*, arXiv:2105.08025v3, Definition 7, equations
(8)--(9). In an n-simplex, a removed-vertex subset of size n-i is split by the parity of
u_j+j, with j starting at one. Its two complementary faces give a term of the table.

The four coboundary certificates are checked by kernel reduction. They establish the
identities directly on the original unnormalized simplicial chains; no normalized-chain
comparison or external computation result is assumed. `decide +kernel` uses kernel
reduction, without native evaluation or a change to resource options.
-/

public section
open CategoryTheory
namespace Smoothability
@[expose] def cupFace0_3_3 : List (ModTwoFacePair 3 3 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩,
      SimplexCategory.mkHom ⟨![3, 4, 5, 6], by decide⟩)]
@[expose] def cupFace1_3_3 : List (ModTwoFacePair 3 3 5) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩)]
@[expose] def cupFace1_3_4 : List (ModTwoFacePair 3 4 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩)]
@[expose] def cupFace2_3_4 : List (ModTwoFacePair 3 4 5) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5], by decide⟩)]
@[expose] def cupFace2_3_5 : List (ModTwoFacePair 3 5 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5, 6], by decide⟩)]
@[expose] def cupFace1_4_3 : List (ModTwoFacePair 4 3 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩)]
@[expose] def cupFace1_4_4 : List (ModTwoFacePair 4 4 7) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 5, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 4, 5, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩)]
@[expose] def cupFace2_4_4 : List (ModTwoFacePair 4 4 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6], by decide⟩)]
@[expose] def cupFace3_4_4 : List (ModTwoFacePair 4 4 5) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩)]
@[expose] def cupFace2_4_5 : List (ModTwoFacePair 4 5 7) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 5, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 4, 5, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6, 7], by decide⟩)]
@[expose] def cupFace3_4_5 : List (ModTwoFacePair 4 5 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩)]
@[expose] def cupFace2_5_4 : List (ModTwoFacePair 5 4 7) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![3, 4, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 5, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4, 5, 6, 7], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 6, 7], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 5, 6, 7], by decide⟩)]
@[expose] def cupFace3_5_4 : List (ModTwoFacePair 5 4 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 4, 5, 6], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5, 6], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩)]
theorem cupFace1_3_3_boundary :
    faceParity (modTwoFaceBoundaryOut cupFace1_3_3 ++
      (modTwoFaceBoundaryLeft cupFace1_4_3 ++ modTwoFaceBoundaryRight cupFace1_3_4 ++
        cupFace0_3_3 ++ cupFace0_3_3.map Prod.swap)) = ∅ := by decide +kernel
theorem cupFace2_4_4_boundary :
    faceParity (modTwoFaceBoundaryOut cupFace2_4_4 ++
      (modTwoFaceBoundaryLeft cupFace2_5_4 ++ modTwoFaceBoundaryRight cupFace2_4_5 ++
        cupFace1_4_4 ++ cupFace1_4_4.map Prod.swap)) = ∅ := by decide +kernel
theorem cupFace3_4_4_boundary :
    faceParity (modTwoFaceBoundaryOut cupFace3_4_4 ++
      (modTwoFaceBoundaryLeft cupFace3_5_4 ++ modTwoFaceBoundaryRight cupFace3_4_5 ++
        cupFace2_4_4 ++ cupFace2_4_4.map Prod.swap)) = ∅ := by decide +kernel
theorem cupFace2_3_4_boundary :
    faceParity (modTwoFaceBoundaryOut cupFace2_3_4 ++
      (modTwoFaceBoundaryLeft cupFace2_4_4 ++ modTwoFaceBoundaryRight cupFace2_3_5 ++
        cupFace1_3_4 ++ cupFace1_4_3.map Prod.swap)) = ∅ := by decide +kernel
end Smoothability
