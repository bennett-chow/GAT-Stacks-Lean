/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.Contract
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual Euclidean values of coordinate arrays and their matrix transformations. -/

noncomputable section
open WithLp
namespace CheegerJiangNaber

/-- The actual Euclidean value of the array of harmonic coordinates. -/
def coordinateValue {M : Type*} {k : ℕ} (u : Fin k → M → ℝ) (x : M) :
    EuclideanSpace ℝ (Fin k) := toLp 2 (fun a => u a x)

/-- Matrix transformation of the coordinate functions agrees with the actual
Euclidean linear action on their values. -/
theorem coordinateValue_transformCoordinates {M : Type*} {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → M → ℝ) (x : M) :
    coordinateValue (transformCoordinates A u) x = A.toEuclideanLin (coordinateValue u x) := rfl

end CheegerJiangNaber
