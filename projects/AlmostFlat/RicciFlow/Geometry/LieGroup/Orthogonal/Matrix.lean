/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import DifferentialGeometry.Geometry.LieGroup.Orthogonal
import RicciFlow.Analysis.Matrix.LyapunovEstimate

/-! # Orthogonal matrices and the existing orthogonal Lie-group manifold

The target has the pinned Cayley-chart manifold structure on linear isometries.
Matrices retain their Euclidean operator norm for calculus. Frobenius geometry
is represented explicitly by the Euclidean vector of all matrix entries.
-/

noncomputable section
open scoped Matrix.Norms.L2Operator Manifold ContDiff

namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal matrices act as linear isometries of Euclidean space. -/
def orthogonalLinearIsometryEquiv :
    orthogonalGroup n ℝ ≃* (EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) :=
  (Unitary.mapEquiv
    { toMulEquiv := (toEuclideanCLM (n := n) (𝕜 := ℝ)).toRingEquiv.toMulEquiv
      map_star' := map_star (toEuclideanCLM (n := n) (𝕜 := ℝ)) }).toMulEquiv.trans
    Unitary.linearIsometryEquiv

@[simp]
theorem orthogonalLinearIsometryEquiv_toCLM (U : orthogonalGroup n ℝ) :
    (orthogonalLinearIsometryEquiv U : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      toEuclideanCLM (𝕜 := ℝ) (U : Matrix n n ℝ) := rfl

/-- The coordinate equivalence is continuous linear for the existing matrix topology. -/
def euclideanCLMEquiv :
    Matrix n n ℝ ≃L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
  (toEuclideanCLM (n := n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

@[simp]
theorem euclideanCLMEquiv_apply (A : Matrix n n ℝ) :
    euclideanCLMEquiv A = toEuclideanCLM (𝕜 := ℝ) A := rfl

/-- All matrix entries as a Euclidean vector, with exactly the Frobenius norm. -/
def frobeniusEuclideanEquiv : Matrix n n ℝ ≃L[ℝ] EuclideanSpace ℝ (n × n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A => WithLp.toLp 2 (fun p : n × n => A p.1 p.2)
      invFun := fun v i j => v (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [DecidableEq n] in
@[simp]
theorem frobeniusEuclideanEquiv_apply (A : Matrix n n ℝ) (i j : n) :
    frobeniusEuclideanEquiv A (i, j) = A i j := rfl

theorem norm_frobeniusEuclideanEquiv (A : Matrix n n ℝ) :
    ‖frobeniusEuclideanEquiv A‖ = frobeniusNorm A := by
  apply (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, frobeniusNorm_sq]
  simp only [Fintype.sum_prod_type, frobeniusEuclideanEquiv_apply]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ∞ω} {f : M → orthogonalGroup n ℝ}

/-- Smoothness into the actual orthogonal Lie group is exactly smoothness of the
matrix entries, in its ambient matrix vector space. -/
theorem contMDiff_orthogonalLinearIsometryEquiv_iff :
    ContMDiff I
      𝓘(ℝ, skewAdjoint.submodule ℝ (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)) k
      (fun x => orthogonalLinearIsometryEquiv (f x)) ↔
    ContMDiff I 𝓘(ℝ, Matrix n n ℝ) k (fun x => (f x : Matrix n n ℝ)) := by
  rw [LinearIsometryEquiv.contMDiff_iff]
  constructor
  · intro h
    have hs := (euclideanCLMEquiv (n := n)).symm.toContinuousLinearMap.contMDiff.comp h
    simpa only [Function.comp_def, orthogonalLinearIsometryEquiv_toCLM,
      ← euclideanCLMEquiv_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hs
  · intro h
    simpa only [Function.comp_def, orthogonalLinearIsometryEquiv_toCLM,
      ContinuousLinearEquiv.coe_coe, euclideanCLMEquiv_apply] using
      (euclideanCLMEquiv (n := n)).toContinuousLinearMap.contMDiff.comp h

end Matrix
