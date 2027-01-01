/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-! # Inertia is preserved by an ordered field extension -/

public section

open scoped TensorProduct

namespace LinearMap.BilinForm

/-- Scalar extension commutes with negation of a bilinear form. -/
theorem baseChange_neg {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V) :
    (-B).baseChange A = -(B.baseChange A) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b w => simp only [baseChange_tmul, LinearMap.neg_apply, neg_smul]

variable {F K V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra F K] [SMulPosStrictMono F K]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- An order-preserving scalar extension preserves both inertia indices, even for
zero or degenerate symmetric forms. -/
theorem inertia_baseChange (B : LinearMap.BilinForm F V) (hB : B.IsSymm) :
    _root_.sigPos (B.baseChange K).toQuadraticMap = _root_.sigPos B.toQuadraticMap ∧
      _root_.sigNeg (B.baseChange K).toQuadraticMap = _root_.sigNeg B.toQuadraticMap := by
  classical
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := exists_orthogonal_basis (isSymm_iff.mp hB)
  let c := b.baseChange K
  have hc (i j) : B.baseChange K (c i) (c j) = algebraMap F K (B (b i) (b j)) := by
    simp [c, Module.Basis.baseChange_apply, baseChange_tmul, Algebra.algebraMap_eq_smul_one]
  have horth : (B.baseChange K).iIsOrtho c := by
    intro i j hij
    change B.baseChange K (c i) (c j) = 0
    rw [hc, hb hij, map_zero]
  have he := hB.equivalent_weightedSumSquares_of_iIsOrtho b hb
  have hB' : (B.baseChange K).IsSymm :=
    isSymm_iff.mpr (LinearMap.BilinForm.IsSymm.baseChange K (isSymm_iff.mp hB))
  have he' := hB'.equivalent_weightedSumSquares_of_iIsOrtho c horth
  have hp (a : F) : 0 < algebraMap F K a ↔ 0 < a := by
    simpa only [map_zero] using
      (algebraMap_strictMono (α := F) K).lt_iff_lt (a := 0) (b := a)
  have hn (a : F) : algebraMap F K a < 0 ↔ a < 0 := by
    simpa only [map_zero] using
      (algebraMap_strictMono (α := F) K).lt_iff_lt (a := a) (b := 0)
  constructor
  · rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he',
      QuadraticForm.sigPos_of_equiv_weightedSumSquares he]
    simp only [hc, hp]
  · rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares he',
      QuadraticForm.sigNeg_of_equiv_weightedSumSquares he]
    simp only [hc, hn]

end LinearMap.BilinForm
