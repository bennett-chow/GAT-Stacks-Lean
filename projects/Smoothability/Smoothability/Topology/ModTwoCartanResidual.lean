/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCocycleTriangles
public import Smoothability.Topology.ModTwoCartanPolynomial
/-! # The finite Cartan identity on actual simplicial cocycle values. -/
public section
open CategoryTheory
open scoped Simplicial
namespace Smoothability
local notation:arg A "⟦" i "," j "," k "⟧" => A (triangleFace i j k (by decide) (by decide))
variable {K : SSet.{0}}
@[expose] def cartanTwoTwoResidualValues (a b : ModTwoCochainValues K 2) :
    ModTwoCochainValues K 6 :=
  fun σ =>
  let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := a (K.map f.op σ)
  let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := b (K.map f.op σ)
  A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,5,6⟧ * B⟦4,5,6⟧ +
  A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,4,5⟧ * B⟦4,5,6⟧ +
  A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
  A⟦0,1,4⟧ * A⟦1,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
  A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,4,5⟧ * B⟦3,5,6⟧ +
  A⟦0,1,2⟧ * A⟦1,2,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
  A⟦0,3,4⟧ * A⟦0,1,2⟧ * B⟦4,5,6⟧ * B⟦2,3,6⟧ +
  A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,5⟧ * B⟦2,5,6⟧ +
  A⟦0,1,2⟧ * A⟦0,1,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
  A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦4,5,6⟧ * B⟦4,5,6⟧ +
  A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,4,6⟧ * B⟦4,5,6⟧ +
  A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,5,6⟧ * B⟦3,4,5⟧ +
  A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,6⟧ * B⟦4,5,6⟧ +
  A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,5,6⟧ * B⟦3,4,5⟧ +
  A⟦0,1,2⟧ * A⟦0,1,2⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
  A⟦1,3,4⟧ * A⟦1,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
  A⟦0,3,4⟧ * A⟦0,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
  A⟦0,3,4⟧ * A⟦0,1,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
  A⟦0,2,4⟧ * A⟦0,1,2⟧ * B⟦4,5,6⟧ * B⟦2,4,6⟧ +
  A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,5,6⟧ * B⟦2,3,6⟧ +
  A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,6⟧ * B⟦2,3,6⟧ +
  A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,5⟧ * B⟦2,3,5⟧
theorem cartanTwoTwoResidualValues_zero (a b : ModTwoCochainValues K 2)
    (ha : modTwoValueDifferential a = 0) (hb : modTwoValueDifferential b = 0) :
    cartanTwoTwoResidualValues a b = 0 := by
  funext σ
  let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := a (K.map f.op σ)
  let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := b (K.map f.op σ)
  have a123 : A⟦1,2,3⟧ = A⟦0,2,3⟧ + A⟦0,1,3⟧ + A⟦0,1,2⟧ :=
    modTwoCocycle_tetrahedron a ha σ
      (SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩)
  have a124 : A⟦1,2,4⟧ = A⟦0,2,4⟧ + A⟦0,1,4⟧ + A⟦0,1,2⟧ :=
    modTwoCocycle_tetrahedron a ha σ
      (SimplexCategory.mkHom ⟨![0, 1, 2, 4], by decide⟩)
  have a134 : A⟦1,3,4⟧ = A⟦0,3,4⟧ + A⟦0,1,4⟧ + A⟦0,1,3⟧ :=
    modTwoCocycle_tetrahedron a ha σ
      (SimplexCategory.mkHom ⟨![0, 1, 3, 4], by decide⟩)
  have a234 : A⟦2,3,4⟧ = A⟦0,3,4⟧ + A⟦0,2,4⟧ + A⟦0,2,3⟧ :=
    modTwoCocycle_tetrahedron a ha σ
      (SimplexCategory.mkHom ⟨![0, 2, 3, 4], by decide⟩)
  have b234 : B⟦2,3,4⟧ = B⟦0,3,4⟧ + B⟦0,2,4⟧ + B⟦0,2,3⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 2, 3, 4], by decide⟩)
  have b235 : B⟦2,3,5⟧ = B⟦0,3,5⟧ + B⟦0,2,5⟧ + B⟦0,2,3⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 2, 3, 5], by decide⟩)
  have b236 : B⟦2,3,6⟧ = B⟦0,3,6⟧ + B⟦0,2,6⟧ + B⟦0,2,3⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 2, 3, 6], by decide⟩)
  have b245 : B⟦2,4,5⟧ = B⟦0,4,5⟧ + B⟦0,2,5⟧ + B⟦0,2,4⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 2, 4, 5], by decide⟩)
  have b246 : B⟦2,4,6⟧ = B⟦0,4,6⟧ + B⟦0,2,6⟧ + B⟦0,2,4⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 2, 4, 6], by decide⟩)
  have b256 : B⟦2,5,6⟧ = B⟦0,5,6⟧ + B⟦0,2,6⟧ + B⟦0,2,5⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 2, 5, 6], by decide⟩)
  have b345 : B⟦3,4,5⟧ = B⟦0,4,5⟧ + B⟦0,3,5⟧ + B⟦0,3,4⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 3, 4, 5], by decide⟩)
  have b346 : B⟦3,4,6⟧ = B⟦0,4,6⟧ + B⟦0,3,6⟧ + B⟦0,3,4⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 3, 4, 6], by decide⟩)
  have b356 : B⟦3,5,6⟧ = B⟦0,5,6⟧ + B⟦0,3,6⟧ + B⟦0,3,5⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 3, 5, 6], by decide⟩)
  have b456 : B⟦4,5,6⟧ = B⟦0,5,6⟧ + B⟦0,4,6⟧ + B⟦0,4,5⟧ :=
    modTwoCocycle_tetrahedron b hb σ
      (SimplexCategory.mkHom ⟨![0, 4, 5, 6], by decide⟩)
  change A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,5,6⟧ * B⟦4,5,6⟧ +
    A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,4,5⟧ * B⟦4,5,6⟧ +
    A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
    A⟦0,1,4⟧ * A⟦1,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
    A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,4,5⟧ * B⟦3,5,6⟧ +
    A⟦0,1,2⟧ * A⟦1,2,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
    A⟦0,3,4⟧ * A⟦0,1,2⟧ * B⟦4,5,6⟧ * B⟦2,3,6⟧ +
    A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,5⟧ * B⟦2,5,6⟧ +
    A⟦0,1,2⟧ * A⟦0,1,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
    A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦4,5,6⟧ * B⟦4,5,6⟧ +
    A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,4,6⟧ * B⟦4,5,6⟧ +
    A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,5,6⟧ * B⟦3,4,5⟧ +
    A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,6⟧ * B⟦4,5,6⟧ +
    A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,5,6⟧ * B⟦3,4,5⟧ +
    A⟦0,1,2⟧ * A⟦0,1,2⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
    A⟦1,3,4⟧ * A⟦1,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
    A⟦0,3,4⟧ * A⟦0,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
    A⟦0,3,4⟧ * A⟦0,1,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
    A⟦0,2,4⟧ * A⟦0,1,2⟧ * B⟦4,5,6⟧ * B⟦2,4,6⟧ +
    A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,5,6⟧ * B⟦2,3,6⟧ +
    A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,6⟧ * B⟦2,3,6⟧ +
    A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,5⟧ * B⟦2,3,5⟧ = 0
  rw [a123, a124, a134, a234,
    b234, b235, b236, b245, b246, b256,
    b345, b346, b356, b456]
  exact cartanTwoTwoPolynomial_zero ![
    A⟦0,1,2⟧, A⟦0,1,3⟧, A⟦0,1,4⟧, A⟦0,1,5⟧, A⟦0,1,6⟧,
    A⟦0,2,3⟧, A⟦0,2,4⟧, A⟦0,2,5⟧, A⟦0,2,6⟧, A⟦0,3,4⟧,
    A⟦0,3,5⟧, A⟦0,3,6⟧, A⟦0,4,5⟧, A⟦0,4,6⟧, A⟦0,5,6⟧,
    B⟦0,1,2⟧, B⟦0,1,3⟧, B⟦0,1,4⟧, B⟦0,1,5⟧, B⟦0,1,6⟧,
    B⟦0,2,3⟧, B⟦0,2,4⟧, B⟦0,2,5⟧, B⟦0,2,6⟧, B⟦0,3,4⟧,
    B⟦0,3,5⟧, B⟦0,3,6⟧, B⟦0,4,5⟧, B⟦0,4,6⟧, B⟦0,5,6⟧]
end Smoothability
