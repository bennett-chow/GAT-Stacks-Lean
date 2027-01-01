/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinorHermitianBound
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # The original Hermitian pairing as a bounded real bilinear map -/

public section
noncomputable section
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

/-- The literal original Hermitian pairing is continuous and bilinear over the
reals, on the unchanged finite-Pi normed spinor space. -/
@[expose] def spinorHermitianRealCLM : S →L[ℝ] S →L[ℝ] ℂ := by
  let B : S →ₗ[ℝ] S →ₗ[ℝ] ℂ := {
    toFun := fun v => (spinorHermitian v).restrictScalars ℝ
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro z
      change spinorHermitian (v + w) z = spinorHermitian v z + spinorHermitian w z
      simp only [map_add, LinearMap.add_apply]
    map_smul' := by
      intro r v
      apply LinearMap.ext
      intro z
      change spinorHermitian (r • v) z = r • spinorHermitian v z
      rw [algebra_compatible_smul ℂ r _, spinorHermitian.map_smulₛₗ,
        LinearMap.smul_apply]
      have hr : (starRingEnd ℂ) (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r :=
        Complex.conj_ofReal r
      rw [hr, algebraMap_smul] }
  exact B.mkContinuous₂ 4 (fun v w => norm_spinorHermitian_le_four_mul_norm v w)

/-- Bundling does not change either argument or the original pairing. -/
theorem spinorHermitianRealCLM_apply (v w : S) :
    spinorHermitianRealCLM v w = spinorHermitian v w := rfl

/-- The accepted four-coordinate estimate bounds the actual bilinear operator norm. -/
theorem norm_spinorHermitianRealCLM_le_four : ‖spinorHermitianRealCLM‖ ≤ 4 := by
  unfold spinorHermitianRealCLM
  exact LinearMap.mkContinuous₂_norm_le _ (by norm_num) _

end Smoothability.PositiveCliffordQuaternionic
