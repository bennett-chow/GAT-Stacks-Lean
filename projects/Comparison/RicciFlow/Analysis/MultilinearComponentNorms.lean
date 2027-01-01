/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.Coordinates.ComponentNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Multilinear operator norms and finite component norms

Evaluation on a fixed finite basis identifies a multilinear map with its actual
finite array of components. Its operator norm is equivalent to the Euclidean
component norm, with constants independent of the multilinear map.
-/

noncomputable section

open DifferentialGeometry.PDE.RicciFlow

namespace ContinuousMultilinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Operator norm and the Euclidean norm of basis components bound each other uniformly.
This includes order zero and a zero-dimensional model space. -/
theorem exists_compL2_basis_norm_equivalence (b : Module.Basis ι ℝ E) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : E [×r]→L[ℝ] ℝ,
      ‖T‖ ≤ C * compL2 (fun slots : Fin r → ι => T (fun j => b (slots j))) ∧
      compL2 (fun slots : Fin r → ι => T (fun j => b (slots j))) ≤ C * ‖T‖ := by
  let L : (E [×r]→L[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r → ι) := {
    toFun T := WithLp.toLp 2 (fun slots => T (fun j => b (slots j)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hL : Function.Injective L := by
    intro T U h
    apply toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin r => b)
    intro slots
    exact congrArg (fun v : EuclideanSpace ℝ (Fin r → ι) => v slots) h
  let : FiniteDimensional ℝ (E [×r]→L[ℝ] ℝ) := FiniteDimensional.of_injective L hL
  have heq (T : E [×r]→L[ℝ] ℝ) : ‖L T‖ =
      compL2 (fun slots : Fin r → ι => T (fun j => b (slots j))) := by
    rw [EuclideanSpace.norm_eq]
    simp only [compL2, compL2Sq, Real.norm_eq_abs, sq_abs]
    rfl
  obtain ⟨K, hK, hanti⟩ := L.injective_iff_antilipschitz.mp hL
  let C : ℝ := K + ‖L.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun T => ⟨?_, ?_⟩⟩
  · have h := ZeroHomClass.bound_of_antilipschitz L hanti T
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [norm_nonneg L.toContinuousLinearMap])
      (compL2_nonneg _))
  · rw [← heq]
    exact (L.toContinuousLinearMap.le_opNorm T).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [K.coe_nonneg]) (norm_nonneg T))

end ContinuousMultilinearMap
