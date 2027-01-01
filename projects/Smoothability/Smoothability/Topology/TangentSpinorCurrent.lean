/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHermitian

/-! # The original Clifford--Hermitian covector -/

public section
noncomputable section
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

/-- The actual Clifford--Hermitian expression is a complex-valued real covector
on the original tangent fibre. -/
@[expose] def spinorCliffordCurrent (s : TangentSpinLift I M) (x : M)
    (ψ φ : s.spinorCore.Fiber x) : TangentSpace I x →ₗ[ℝ] ℂ where
  toFun v := s.spinorHermitianFiber x (s.tangentCliffordFiber x v ψ) φ
  map_add' v w := by
    simp only [map_add, LinearMap.add_apply]
  map_smul' r v := by
    rw [(s.tangentCliffordFiber x).map_smul, LinearMap.smul_apply]
    change spinorHermitian (r • (id (α := S) (s.tangentCliffordFiber x v ψ)))
        (id (α := S) φ) =
      r • spinorHermitian (id (α := S) (s.tangentCliffordFiber x v ψ)) (id (α := S) φ)
    rw [algebra_compatible_smul ℂ r _, spinorHermitian.map_smulₛₗ, LinearMap.smul_apply]
    have hr : (starRingEnd ℂ) (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r :=
      Complex.conj_ofReal r
    rw [hr, algebraMap_smul]

/-- Evaluation retains the original Clifford action and original fibre pairing. -/
theorem spinorCliffordCurrent_apply (s : TangentSpinLift I M) (x : M)
    (ψ φ : s.spinorCore.Fiber x) (v : TangentSpace I x) :
    s.spinorCliffordCurrent x ψ φ v =
      s.spinorHermitianFiber x (s.tangentCliffordFiber x v ψ) φ := rfl

end Smoothability.TangentSpinLift
