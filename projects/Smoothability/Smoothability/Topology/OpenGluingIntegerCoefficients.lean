/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluingLocalOrientation
public import Smoothability.Topology.RelativeIntegerCoefficients

/-! # Coefficient change preserves the original excision restrictions -/

public section
noncomputable section

open CategoryTheory Topology TopologicalSpace

namespace Smoothability.OpenGluing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Opens X} {V : Opens Y} (e : U ≃ₜ V) (k : Type) [CommRing k]

/-- The left restricted class over any coefficient ring is the actual integer coefficient image. -/
theorem leftRelativeClass_integerCast (n : ℕ) (u : singularModuleHomology ℤ n (OpenGluing e)) :
    relativeHomologyIntegerCast k (leftRelativePair U) n (leftRelativeClass e ℤ n u) =
      leftRelativeClass e k n (singularHomologyIntegerCast k (OpenGluing e) n u) := by
  let := leftExcisionMap_isIso e k n
  apply (asIso (TopPair.singularHomologyMap (leftExcisionMap e)
    (ModuleCat.of k k) n)).toLinearEquiv.injective
  change TopPair.singularHomologyMap (leftExcisionMap e) (ModuleCat.of k k) n
    (relativeHomologyIntegerCast k (leftRelativePair U) n
      (leftRelativeClass e ℤ n u)) =
    TopPair.singularHomologyMap (leftExcisionMap e) (ModuleCat.of k k) n
      (leftRelativeClass e k n (singularHomologyIntegerCast k (OpenGluing e) n u))
  exact (relativeHomologyIntegerCast_naturality k (leftRelativePair U)
    (leftExcisionMap e) n (leftRelativeClass e ℤ n u)).symm.trans
    ((congrArg (relativeHomologyIntegerCast k (relativeToRight e) n)
      (leftRelativeClass_map e ℤ n u)).trans
      ((relativeHomologyIntegerCast_absolute k (relativeToRight e) n u).trans
        (leftRelativeClass_map e k n
          (singularHomologyIntegerCast k (OpenGluing e) n u)).symm))

/-- The right restricted class over any coefficient ring is the actual integer coefficient image. -/
theorem rightRelativeClass_integerCast (n : ℕ) (u : singularModuleHomology ℤ n (OpenGluing e)) :
    relativeHomologyIntegerCast k (rightRelativePair V) n (rightRelativeClass e ℤ n u) =
      rightRelativeClass e k n (singularHomologyIntegerCast k (OpenGluing e) n u) := by
  let := rightExcisionMap_isIso e k n
  apply (asIso (TopPair.singularHomologyMap (rightExcisionMap e)
    (ModuleCat.of k k) n)).toLinearEquiv.injective
  change TopPair.singularHomologyMap (rightExcisionMap e) (ModuleCat.of k k) n
    (relativeHomologyIntegerCast k (rightRelativePair V) n
      (rightRelativeClass e ℤ n u)) =
    TopPair.singularHomologyMap (rightExcisionMap e) (ModuleCat.of k k) n
      (rightRelativeClass e k n (singularHomologyIntegerCast k (OpenGluing e) n u))
  exact (relativeHomologyIntegerCast_naturality k (rightRelativePair V)
    (rightExcisionMap e) n (rightRelativeClass e ℤ n u)).symm.trans
    ((congrArg (relativeHomologyIntegerCast k (relativeToLeft e) n)
      (rightRelativeClass_map e ℤ n u)).trans
      ((relativeHomologyIntegerCast_absolute k (relativeToLeft e) n u).trans
        (rightRelativeClass_map e k n
          (singularHomologyIntegerCast k (OpenGluing e) n u)).symm))

end Smoothability.OpenGluing
