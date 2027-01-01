/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-! # Norm of a simple exterior product

The canonical Hilbert norm of a simple exterior product is the square root of its
Gram determinant, including empty and linearly dependent families.
-/

set_option autoImplicit false
noncomputable section

namespace exteriorPower

/-- The norm of a simple exterior product is the square root of its Gram determinant. -/
theorem norm_ιMulti_eq_sqrt_det_gram
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (l : ℕ) (v : Fin l → V) :
    ‖ιMulti ℝ l v‖ = Real.sqrt (Matrix.gram ℝ v).det := by
  rw [norm_eq_sqrt_real_inner, inner_ιMulti_self]

end exteriorPower
