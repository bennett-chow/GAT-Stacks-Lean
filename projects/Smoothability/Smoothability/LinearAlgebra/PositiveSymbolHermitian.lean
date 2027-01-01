/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveCliffordQuaternionic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Hermitian positive symbols and original Clifford reversion

The existing positive symbol is fixed by conjugate transpose. Consequently its
existing real algebra representation intertwines Clifford reversion with matrix
conjugate transpose. This concerns reversion, not the full Clifford star.
-/

public section
noncomputable section

namespace Smoothability.PositiveCliffordQuaternionic

/-- Every original positive Clifford symbol is a Hermitian matrix. -/
theorem symbol_conjTranspose (v : Fin 4 → ℝ) :
    (symbol v).conjTranspose = symbol v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol, Matrix.conjTranspose, sub_eq_add_neg]

/-- The original real representation sends reversion to conjugate transpose. -/
theorem representation_reverse
    (a : CliffordAlgebra (TauCeti.realCliffordForm 4 0)) :
    representation (CliffordAlgebra.reverse a) = (representation a).conjTranspose := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
      simp only [CliffordAlgebra.reverse.commutes, representation.commutes]
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,
        star_trivial, Matrix.conjTranspose_one]
  | ι v =>
      simp only [CliffordAlgebra.reverse_ι, representation_ι, symbol_conjTranspose]
  | mul a b ha hb =>
      simp only [CliffordAlgebra.reverse.map_mul, map_mul,
        Matrix.conjTranspose_mul, ha, hb]
  | add a b ha hb =>
      simp only [map_add, Matrix.conjTranspose_add, ha, hb]

end Smoothability.PositiveCliffordQuaternionic
