/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.WuClassCore
public import Smoothability.Topology.CohomologicalWuBasis
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Actual mod-two Kummer cohomology and the exceptional isotropic subspace -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- The actual mod-two middle cohomology is finite dimensional. -/
theorem surface_modTwoCohomology_finite :
    Module.Finite (ZMod 2) (singularModuleCohomology (ZMod 2) 2 Surface) :=
  modTwoCohomology_finite negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental

/-- The actual mod-two middle cohomology has dimension twenty-two. -/
theorem surface_modTwoCohomology_finrank :
    Module.finrank (ZMod 2) (singularModuleCohomology (ZMod 2) 2 Surface) = 22 := by
  rw [modTwoCohomology_finrank negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental, surface_integralH2_finrank_twentyTwo]

/-- The original mod-two cohomology group has exactly two to the twenty-two classes. -/
theorem surface_modTwoCohomology_natCard :
    Nat.card (singularModuleCohomology (ZMod 2) 2 Surface) = 2 ^ 22 := by
  rw [modTwoCohomology_natCard negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental, surface_integralH2_finrank_twentyTwo]

/-- All pairs of original exceptional classes, including self-pairs, vanish modulo two. -/
theorem exceptionalModTwoClass_pairing (i j : TorusFixedIndex) :
    modTwoIntersection negativeExceptionalFundamentalClass
      (exceptionalModTwoClass i) (exceptionalModTwoClass j) = 0 := by
  by_cases hij : i = j
  · subst j
    exact exceptionalModTwoClass_square i
  · change singularModuleIntersection (ZMod 2)
      (singularHomologyIntegerCast (ZMod 2) Surface 4
        (integralSingularHomologyModuleEquiv 4 Surface negativeExceptionalFundamentalClass))
      (singularCohomologyIntegerCast (ZMod 2) Surface 2 (exceptionalIntegralClass i))
      (singularCohomologyIntegerCast (ZMod 2) Surface 2 (exceptionalIntegralClass j)) = 0
    rw [singularIntegerCast_intersection,
      exceptionalIntegralClass_intersection_other _ i j hij, map_zero]

/-- The span is formed inside the actual mod-two cohomology group. -/
@[expose] def exceptionalModTwoSpan :
    Submodule (ZMod 2) (singularModuleCohomology (ZMod 2) 2 Surface) :=
  Submodule.span (ZMod 2) (Set.range exceptionalModTwoClass)

/-- The entire exceptional span is isotropic for the actual cup pairing. -/
theorem exceptionalModTwoSpan_le_orthogonal :
    exceptionalModTwoSpan ≤
      (modTwoIntersection negativeExceptionalFundamentalClass).orthogonal
        exceptionalModTwoSpan := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  intro a ha
  have hs : exceptionalModTwoSpan ≤
      LinearMap.ker ((modTwoIntersection negativeExceptionalFundamentalClass).flip
        (exceptionalModTwoClass i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact exceptionalModTwoClass_pairing j i
  exact hs ha

/-- Sixteen exceptional classes span at most eleven dimensions modulo two. This prevents
their pairings from certifying evenness of the twenty-two-dimensional whole cohomology. -/
theorem exceptionalModTwoSpan_finrank_le_eleven :
    Module.finrank (ZMod 2) exceptionalModTwoSpan ≤ 11 := by
  let := surface_modTwoCohomology_finite
  have hle := Submodule.finrank_mono exceptionalModTwoSpan_le_orthogonal
  rw [LinearMap.BilinForm.finrank_orthogonal
    (modTwoIntersection_isPerfPair negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental).nondegenerate,
    surface_modTwoCohomology_finrank] at hle
  omega

/-- The original exceptional classes do not span actual mod-two middle cohomology. -/
theorem exceptionalModTwoSpan_ne_top : exceptionalModTwoSpan ≠ ⊤ := by
  intro h
  have he := exceptionalModTwoSpan_finrank_le_eleven
  rw [h, finrank_top, surface_modTwoCohomology_finrank] at he
  omega

/-- The sixteen exceptional reductions cannot even form an independent mod-two family. -/
theorem exceptionalModTwoClass_not_linearIndependent :
    ¬ LinearIndependent (ZMod 2) exceptionalModTwoClass := by
  intro h
  have he := exceptionalModTwoSpan_finrank_le_eleven
  unfold exceptionalModTwoSpan at he
  rw [finrank_span_eq_card h] at he
  norm_num [TorusFixedIndex] at he

/-- The actual Wu class lies in the orthogonal complement of the exceptional span. -/
theorem surfaceWuTwo_mem_exceptional_orthogonal :
    surfaceWuTwo ∈ (modTwoIntersection negativeExceptionalFundamentalClass).orthogonal
      exceptionalModTwoSpan := by
  have hs : exceptionalModTwoSpan ≤
      LinearMap.ker ((modTwoIntersection negativeExceptionalFundamentalClass).flip
        surfaceWuTwo) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change modTwoIntersection negativeExceptionalFundamentalClass
      (exceptionalModTwoClass i) surfaceWuTwo = 0
    rw [(modTwoIntersection_isSymm negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental).eq]
    exact surfaceWuTwo_exceptional_pairing i
  exact fun _ ha => hs ha

end Smoothability.Kummer
