/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.InertiaBaseChange
public import Smoothability.LinearAlgebra.IntegralLattice.DefiniteComparison

/-! # Real and rational invariants of an actual integral lattice -/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Passing from the rational ambient pairing to its real extension preserves both indices. -/
theorem real_inertia_eq (L : IntegralLattice V) :
    _root_.sigPos (L.form.baseChange ℝ).toQuadraticMap = L.sigPos ∧
      _root_.sigNeg (L.form.baseChange ℝ).toQuadraticMap = L.sigNeg := by
  have := L.finiteDimensional
  exact L.form.inertia_baseChange L.isSymm

/-- Real positive definiteness agrees with the producer's integral predicate. -/
theorem real_posDef_iff_integral_positiveDefinite (L : IntegralLattice V) :
    (L.form.baseChange ℝ).toQuadraticMap.PosDef ↔
      IndexTheory.Donaldson.PositiveDefinite L.integralForm := by
  have := L.finiteDimensional
  exact (LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff L.isSymm).trans
    L.isPosDef_iff_integral_positiveDefinite

/-- Real negative definiteness agrees with the same producer sign convention. -/
theorem real_negDef_iff_integral_negativeDefinite (L : IntegralLattice V) :
    (-(L.form.baseChange ℝ).toQuadraticMap).PosDef ↔
      IndexTheory.Donaldson.PositiveDefinite (-L.integralForm) := by
  have := L.finiteDimensional
  rw [← LinearMap.BilinMap.toQuadraticMap_neg, ← LinearMap.BilinForm.baseChange_neg]
  exact (LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff L.isSymm.neg).trans
    L.isNegDef_iff_integral_negativeDefinite

/-- The signed integer invariant is the ordinary difference of the real inertia indices. -/
theorem signatureNumber_eq_real_inertia_difference (L : IntegralLattice V) :
    L.signatureNumber = (_root_.sigPos (L.form.baseChange ℝ).toQuadraticMap : ℤ) -
      _root_.sigNeg (L.form.baseChange ℝ).toQuadraticMap := by
  rw [L.real_inertia_eq.1, L.real_inertia_eq.2, signatureNumber]

end TauCeti.IntegralLattice
