/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Multilinear operator norms from unit-direction evaluations -/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniform bound on all unit-ball directions controls the full multilinear
operator norm, including order zero and trivial domain spaces. -/
theorem norm_multilinear_le_of_unit_ball {n : ℕ} (f : E [×n]→L[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v : Fin n → E, (∀ i, ‖v i‖ ≤ 1) → ‖f v‖ ≤ C) : ‖f‖ ≤ C := by
  induction n with
  | zero =>
    simpa only [ContinuousMultilinearMap.fin0_apply_norm] using hf 0 (by simp)
  | succ n ih =>
    rw [← (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).norm_map f]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro x hx
    apply ih
    intro v hv
    exact hf (Fin.cons x v) (Fin.forall_fin_succ.mpr ⟨hx.le, hv⟩)

/-- Bounds on all evaluations of a multilinear-valued tensor control its
operator norm without a dimension-dependent factor. -/
theorem norm_multilinear_valued_le_of_evaluations
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m n : ℕ}
    (T : E [×m]→L[ℝ] (P [×n]→L[ℝ] F)) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ v : Fin n → P, (∀ i, ‖v i‖ ≤ 1) →
      ‖ContinuousLinearMap.compContinuousMultilinearMap
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => P) F v) T‖ ≤ C) : ‖T‖ ≤ C := by
  apply norm_multilinear_le_of_unit_ball T hC
  intro w hw
  apply norm_multilinear_le_of_unit_ball (T w) hC
  intro v hv
  have hprod : ∏ i, ‖w i‖ ≤ (1 : ℝ) := by
    simpa using Finset.prod_le_prod₀ (fun i _ => norm_nonneg (w i)) (fun i _ => hw i)
  exact ((ContinuousMultilinearMap.le_of_opNorm_le (hT v hv) w).trans
    (mul_le_of_le_one_right hC hprod))

end RicciFlow.Analysis
