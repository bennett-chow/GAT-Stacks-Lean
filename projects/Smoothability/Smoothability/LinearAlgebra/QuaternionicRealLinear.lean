/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinChiralAction

/-! # The original quaternionic maps as real continuous linear maps

These bundles retain the exact existing full and chiral functions. The chiral
carriers are the original chirality eigenspaces with their inherited topology.
-/

public section
noncomputable section

namespace Smoothability.PositiveCliffordQuaternionic

local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The original full quaternionic map, bundled over the real scalar field. -/
@[expose] def quaternionicRealContinuousLinearMap : S →L[ℝ] S where
  toFun := quaternionic
  map_add' := quaternionic.map_add
  map_smul' := quaternionic_real_smul
  cont := continuous_quaternionic

/-- Bundling retains the literal original full quaternionic function. -/
theorem quaternionicRealContinuousLinearMap_apply (ψ : S) :
    quaternionicRealContinuousLinearMap ψ = quaternionic ψ := rfl

/-- The actual positive chiral quaternionic restriction, with the same real action
and the original eigenspace topology. -/
@[expose] def positiveChiralQuaternionicRealContinuousLinearMap : E(1) →L[ℝ] E(1) where
  toFun := positiveChiralQuaternionic
  map_add' := positiveChiralQuaternionic.map_add
  map_smul' r ψ := by
    apply Subtype.ext
    exact quaternionic_real_smul r ψ.val
  cont := continuous_positiveChiralQuaternionic

/-- No positive chiral coordinate transport is hidden in the bundled map. -/
theorem positiveChiralQuaternionicRealContinuousLinearMap_apply (ψ : E(1)) :
    positiveChiralQuaternionicRealContinuousLinearMap ψ = positiveChiralQuaternionic ψ := rfl

/-- The actual negative chiral restriction retains its original coordinate order
and signs, and is continuous and linear over the real scalar field. -/
@[expose] def negativeChiralQuaternionicRealContinuousLinearMap : E(-1) →L[ℝ] E(-1) where
  toFun := negativeChiralQuaternionic
  map_add' := negativeChiralQuaternionic.map_add
  map_smul' r ψ := by
    apply Subtype.ext
    exact quaternionic_real_smul r ψ.val
  cont := continuous_negativeChiralQuaternionic

/-- No negative chiral coordinate transport is hidden in the bundled map. -/
theorem negativeChiralQuaternionicRealContinuousLinearMap_apply (ψ : E(-1)) :
    negativeChiralQuaternionicRealContinuousLinearMap ψ = negativeChiralQuaternionic ψ := rfl

end Smoothability.PositiveCliffordQuaternionic
