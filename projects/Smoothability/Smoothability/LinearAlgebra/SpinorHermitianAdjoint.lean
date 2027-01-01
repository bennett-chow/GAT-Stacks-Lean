/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinorHermitianPairing
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-! # Literal Hermitian adjoint on the original complex spinor operators -/

public section
noncomputable section
open scoped Matrix

namespace Smoothability.PositiveCliffordQuaternionic

local notation "S" => Fin 4 → ℂ
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Op" => S →L[ℂ] S

/-- Conjugate transpose of the actual coordinate matrix, reconstructed as an
operator on the unchanged original Pi-normed spinor space. This operation on
complex operators is continuous and linear over the real scalar field. -/
@[expose] def spinorHermitianAdjointRealCLM : Op →L[ℝ] Op := by
  let toMatrix : Op →ₗ[ℂ] Mat :=
    LinearMap.toMatrix'.toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)
  let fromMatrix : Mat →ₗ[ℂ] Op :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  let conjugateTranspose : Mat →L[ℝ] Mat := {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := fun r A => by
      simpa only [star_trivial, RingHom.id_apply] using Matrix.conjTranspose_smul r A
    cont := continuous_id.matrix_conjTranspose }
  exact (fromMatrix.toContinuousLinearMap.restrictScalars ℝ).comp
    (conjugateTranspose.comp (toMatrix.toContinuousLinearMap.restrictScalars ℝ))

/-- The bundled real-linear operation retains the literal original matrix
conjugate transpose and its original action on spinors. -/
theorem spinorHermitianAdjointRealCLM_apply (A : S →L[ℂ] S) (v : S) :
    spinorHermitianAdjointRealCLM A v =
      (LinearMap.toMatrix' A.toLinearMap).conjTranspose *ᵥ v := rfl

/-- The literal original Hermitian form identifies this conjugate transpose
as the adjoint, without changing the spinor norm or installing an inner product. -/
theorem spinorHermitian_apply_adjoint (A : S →L[ℂ] S) (u v : S) :
    spinorHermitian (A u) v =
      spinorHermitian u (spinorHermitianAdjointRealCLM A v) := by
  rw [spinorHermitianAdjointRealCLM_apply]
  have h := spinorHermitian_mulVec (LinearMap.toMatrix' A.toLinearMap) u v
  rw [LinearMap.toMatrix'_mulVec] at h
  exact h

end Smoothability.PositiveCliffordQuaternionic
