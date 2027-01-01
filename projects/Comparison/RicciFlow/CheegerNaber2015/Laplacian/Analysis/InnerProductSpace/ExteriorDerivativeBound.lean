/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorBounds

/-! Norm bound for a single slot replacement in the canonical exterior product. -/
noncomputable section
open scoped BigOperators

/-- One slot replacement costs its norm and the bounds of the remaining slots. -/
theorem exteriorPower.norm_ιMulti_update_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (v : Fin k → E)
    {L : ℝ} (hv : ∀ i, ‖v i‖ ≤ L) (j : Fin k) (w : E) :
    ‖exteriorPower.ιMulti ℝ k (Function.update v j w)‖ ≤ ‖w‖ * L ^ (k - 1) := by
  classical
  calc
    _ ≤ ∏ i, ‖Function.update v j w i‖ := exteriorPower.norm_ιMulti_le_prod_norm _
    _ = ‖w‖ * ∏ i ∈ Finset.univ.erase j, ‖v i‖ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    _ ≤ ‖w‖ * L ^ (k - 1) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg w)
      calc
        _ ≤ ∏ _i ∈ Finset.univ.erase j, L :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)
        _ = _ := by simp

