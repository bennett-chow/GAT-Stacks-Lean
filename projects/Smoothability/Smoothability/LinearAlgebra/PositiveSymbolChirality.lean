/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveCliffordQuaternionic

/-! # The original positive symbol reverses the actual chirality eigenspace -/

public section
noncomputable section
open scoped Matrix

namespace Smoothability.PositiveCliffordQuaternionic

/-- Clifford multiplication by an original real vector sends the original
chirality eigenspace at `r` into the original eigenspace at `-r`. -/
theorem symbol_mem_eigenspace_neg (v : Fin 4 → ℝ) (r : ℂ)
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) r) :
    symbol v *ᵥ (ψ : Fin 4 → ℂ) ∈
      Module.End.eigenspace (Matrix.toLin' chirality) (-r) := by
  apply Module.End.mem_eigenspace_iff.mpr
  have hψ : chirality *ᵥ (ψ : Fin 4 → ℂ) = r • (ψ : Fin 4 → ℂ) :=
    Module.End.mem_eigenspace_iff.mp ψ.property
  change chirality *ᵥ (symbol v *ᵥ (ψ : Fin 4 → ℂ)) =
    (-r) • (symbol v *ᵥ (ψ : Fin 4 → ℂ))
  rw [chirality_symbol, hψ, Matrix.mulVec_smul, neg_smul]

end Smoothability.PositiveCliffordQuaternionic
