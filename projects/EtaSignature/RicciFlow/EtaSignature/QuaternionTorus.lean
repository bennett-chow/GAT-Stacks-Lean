/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.NormalForm

/-! # Quaternion circle factors in the signature torus convention

This bridge fixes the ordering and signs of the two real rotation planes in the
positive quaternion frame. It is reusable for two-sided quaternion actions.
-/

namespace RicciFlow.EtaSignature

open IndexTheory.TwoSidedChar IndexTheory.SphericalCotangentDefect
open scoped Quaternion Matrix

/-- Left and conjugated right circle multiplication have phases α/β and αβ,
respectively, in the two specified positive real planes. -/
theorem twoMat_coeCircle (α β : Circle) :
    twoMat (Quaternion.coeComplex (α : ℂ)) (Quaternion.coeComplex (β : ℂ)) =
      torusMatrix (α * β⁻¹) (α * β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMat, leftMulMatrix, rightConjMulMatrix, torusMatrix, Matrix.mul_apply,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

end RicciFlow.EtaSignature
