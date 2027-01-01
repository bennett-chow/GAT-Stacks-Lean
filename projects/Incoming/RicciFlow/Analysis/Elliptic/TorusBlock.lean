/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviBlock
import RicciFlow.Analysis.Elliptic.FlatMeasure

/-! # The product chart on the square torus

Take the spatial background in a coordinate frame. The flat background
has coefficient M. Apply the previous calculation to the two potentials
using the actual translated quotient chart on the torus.
-/

open Real

namespace Matrix

/-- The block diagonal background adds to the two diagonal blocks. -/
theorem adjoinFlat_add {n : ℕ} (A G : Matrix (Fin n) (Fin n) ℂ) (M k : ℝ) :
    A.adjoinFlat M + G.adjoinFlat k = (A + G).adjoinFlat (M + k) := by
  ext i j : 1
  cases i <;> cases j <;> simp [adjoinFlat]

end Matrix

namespace AddCircle

variable {p : ℝ} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translate a product potential into a chart with flat center z. -/
def chartSum (f : E → ℝ) (b : AddCircle p × AddCircle p → ℝ)
    (z : AddCircle p × AddCircle p) (x : E × ℝ × ℝ) : ℝ :=
  f x.1 + b (z + squareQuotient p x.2)

/-- The product matrix is the spatial matrix with coefficient M plus
the flat Levi derivative in the last direction. -/
theorem chartSum_block (A : Matrix (Fin n) (Fin n) ℂ) (f : E → ℝ) (u v : Fin n → E)
    (b : AddCircle p × AddCircle p → ℝ) (z : AddCircle p × AddCircle p) (M : ℝ) :
    A.adjoinFlat M + chartLevi (chartSum f b z)
      (productAxes u (1, (0 : ℝ))) (productAxes v ((0 : ℝ), 1)) =
      (A + chartLevi f u v).adjoinFlat (M + flatLevi b z) := by
  unfold chartSum
  rw [chartLevi_separated f (fun y => b (z + squareQuotient p y)), Matrix.adjoinFlat_add]
  obtain ⟨x, y⟩ := z
  simp [flatLevi, squareQuotient, Prod.mk_add_mk]

/-- The normalized measure density computed in the product chart. -/
theorem chartSum_coefficient (A : Matrix (Fin n) (Fin n) ℂ) (f : E → ℝ) (u v : Fin n → E)
    (b : AddCircle p × AddCircle p → ℝ) (z : AddCircle p × AddCircle p)
    {M : ℝ} (hm : 0 < M) :
    (A.adjoinFlat M + chartLevi (chartSum f b z)
      (productAxes u (1, (0 : ℝ))) (productAxes v ((0 : ℝ), 1))).topCoefficient /
      ((n + 1 : ℝ) * M) = (A + chartLevi f u v).topCoefficient * (1 + flatLevi b z / M) := by
  rw [chartSum_block, Matrix.normalized_adjoinFlat _ hm]

end AddCircle
