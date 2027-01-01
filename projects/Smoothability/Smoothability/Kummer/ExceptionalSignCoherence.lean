/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalTranslationClasses
public import Smoothability.Kummer.TranslationOrientation
public import Smoothability.Topology.ModuleIntersectionNaturality

/-! # Coherence of all sixteen actual exceptional orientation signs -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Every actual half-period translation between distinct centres is nontrivial. -/
theorem torusFixedPoint_sub_ne_zero {i j : TorusFixedIndex} (hij : i ≠ j) :
    torusFixedPoint j - torusFixedPoint i ≠ 0 := by
  intro h
  exact hij (torusFixedPoint_injective (sub_eq_zero.mp h)).symm

theorem torusFixedPoint_sub_fixed (i j : TorusFixedIndex) :
    -(torusFixedPoint j - torusFixedPoint i) = torusFixedPoint j - torusFixedPoint i := by
  simp only [sub_eq_add_neg, neg_add, torusFixedPoint_fixed]

/-- The original translations act transitively on the actual sixteen centres. -/
theorem torusFixedTranslation_transitive (i j : TorusFixedIndex) :
    torusFixedTranslation (torusFixedPoint j - torusFixedPoint i)
      (torusFixedPoint_sub_fixed i j) i = j := by
  apply torusFixedPoint_injective
  rw [torusFixedPoint_translation, sub_add_cancel]

/-- All sixteen original integral exceptional classes have exactly the same self-intersection
for the same given global fundamental class. -/
theorem exceptionalIntegralClass_self_intersection_same
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i j : TorusFixedIndex) :
    singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface u)
      (exceptionalIntegralClass i) (exceptionalIntegralClass i) =
    singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface u)
      (exceptionalIntegralClass j) (exceptionalIntegralClass j) := by
  by_cases hij : i = j
  · rw [hij]
  let a := torusFixedPoint j - torusFixedPoint i
  have ha : -a = a := torusFixedPoint_sub_fixed i j
  have ha0 : a ≠ 0 := torusFixedPoint_sub_ne_zero hij
  have hp : torusFixedTranslation a ha i = j := torusFixedTranslation_transitive i j
  let f := ContinuousMap.ofClass (surfaceHalfTranslation a ha)
  have hf : singularModuleHomologyMap ℤ 4 f
      (integralSingularHomologyModuleEquiv 4 Surface u) =
      integralSingularHomologyModuleEquiv 4 Surface u := by
    rw [← integralSingularHomologyModuleEquiv_naturality,
      surfaceHalfTranslation_preserves_fundamentalClass a ha ha0 u hu]
  have h := singularIntegerCast_intersection_invariant ℚ f
    (integralSingularHomologyModuleEquiv 4 Surface u) hf
    (exceptionalIntegralClass i) (exceptionalIntegralClass i)
  change singularModuleIntersection ℚ (integralHomologyRationalMap Surface 4 u)
    (singularModuleCohomologyMap ℚ 2 f (exceptionalRationalClass i))
    (singularModuleCohomologyMap ℚ 2 f (exceptionalRationalClass i)) =
    singularModuleIntersection ℚ (integralHomologyRationalMap Surface 4 u)
      (exceptionalRationalClass i) (exceptionalRationalClass i) at h
  rw [exceptionalRationalClass_translation a ha, hp,
    exceptionalRationalClass_intersection, exceptionalRationalClass_intersection] at h
  exact (Int.cast_injective h).symm

/-- The original integer exceptional pairing changes sign with the original global class. -/
theorem exceptionalIntegralClass_self_intersection_neg
    (u : integralSingularHomology 4 Surface) (i : TorusFixedIndex) :
    singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface (-u))
      (exceptionalIntegralClass i) (exceptionalIntegralClass i) =
    -singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface u)
      (exceptionalIntegralClass i) (exceptionalIntegralClass i) := by
  rw [map_neg, singularModuleIntersection_apply, singularModuleIntersection_apply, map_neg]

/-- A single global orientation makes all sixteen original exceptional squares
equal to minus two. -/
theorem exists_fundamentalClass_exceptional_squares_negative :
    ∃ u : integralSingularHomology 4 Surface, IsFundamentalClass4 u ∧
      ∀ i : TorusFixedIndex,
        singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface u)
          (exceptionalIntegralClass i) (exceptionalIntegralClass i) = -2 := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 Surface
  let i₀ : TorusFixedIndex := ((0, 0), (0, 0))
  rcases exceptionalIntegralClass_self_intersection_unit u hu i₀ with h | h
  · refine ⟨u, hu, fun i => ?_⟩
    exact (exceptionalIntegralClass_self_intersection_same u hu i i₀).trans h
  · refine ⟨-u, isFundamentalClass4_neg u hu, fun i => ?_⟩
    rw [exceptionalIntegralClass_self_intersection_neg,
      exceptionalIntegralClass_self_intersection_same u hu i i₀, h]

end Smoothability.Kummer
