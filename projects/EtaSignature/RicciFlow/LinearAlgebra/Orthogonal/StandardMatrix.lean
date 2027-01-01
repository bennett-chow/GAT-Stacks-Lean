/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.Topology.SphericalCotangentDefect
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Standard matrices of orthogonal intertwiners -/

namespace IndexTheory.SphericalCotangentDefect

open scoped Matrix
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The standard matrix of a real linear isometry is orthogonal. -/
theorem standardMatrix_linearIsometryEquiv_orthogonal (C : E4 ≃ₗᵢ[ℝ] E4) :
    (standardMatrix C.toLinearEquiv.toLinearMap)ᵀ *
      standardMatrix C.toLinearEquiv.toLinearMap = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp
    (C.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin 4) ℝ)
      (EuclideanSpace.basisFun (Fin 4) ℝ))

/-- An isometric intertwining equation gives the actual orthogonal matrix conjugacy. -/
theorem standardMatrix_eq_conj_of_intertwining (A B C : E4 ≃ₗᵢ[ℝ] E4)
    (h : B * C = C * A) :
    standardMatrix A.toLinearEquiv.toLinearMap =
      (standardMatrix C.toLinearEquiv.toLinearMap)ᵀ *
        standardMatrix B.toLinearEquiv.toLinearMap *
          standardMatrix C.toLinearEquiv.toLinearMap := by
  have hm := congrArg (fun f : E4 ≃ₗᵢ[ℝ] E4 => standardMatrix f.toLinearEquiv.toLinearMap) h
  have hmul (f g : E4 ≃ₗᵢ[ℝ] E4) :
      standardMatrix (f * g).toLinearEquiv.toLinearMap =
        standardMatrix f.toLinearEquiv.toLinearMap * standardMatrix g.toLinearEquiv.toLinearMap :=
    LinearMap.toMatrix_mul _ _ _
  rw [hmul, hmul] at hm
  rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc,
    standardMatrix_linearIsometryEquiv_orthogonal, Matrix.one_mul]

end IndexTheory.SphericalCotangentDefect
