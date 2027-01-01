/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Unit vectors in kernels of scalar linear functionals

A real normed subspace of dimension at least two contains a unit vector killed
by any scalar linear functional. The ambient space need not be finite dimensional.
The cylindrical normalization cone uses this to select a transverse direction.
-/

open Module NormedSpace
noncomputable section

namespace Submodule

/-- A subspace of dimension at least two has a unit vector killed by any
real-valued linear functional. -/
theorem exists_unit_mem_ker_of_two_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) (hP : 2 ≤ finrank ℝ P) (φ : E →ₗ[ℝ] ℝ) :
    ∃ v : E, v ∈ P ∧ ‖v‖ = 1 ∧ φ v = 0 := by
  let f : P →ₗ[ℝ] ℝ := φ.comp P.subtype
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro hzero
    have hdim := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp hzero)
    have hsmall : finrank ℝ P ≤ 1 := by simpa using hdim
    omega
  obtain ⟨w, hw, hne⟩ := exists_mem_ne_zero_of_ne_bot hk
  have hwne : (w : E) ≠ 0 := by
    intro hz
    apply hne
    exact Subtype.ext hz
  refine ⟨normalize (w : E), ?_, norm_normalize hwne, ?_⟩
  · exact P.smul_mem _ w.property
  · change φ (‖(w : E)‖⁻¹ • (w : E)) = 0
    rw [map_smul]
    have hz : φ (w : E) = 0 := hw
    rw [hz, smul_zero]

end Submodule
end
