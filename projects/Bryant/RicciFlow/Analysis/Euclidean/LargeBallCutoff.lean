/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Arbitrarily small cutoff slopes on expanding Euclidean balls -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Euclidean
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a prescribed minimum radius and slope, dilation of a fixed cutoff gives
a compact cutoff equal to one on a closed ball and supported in its double. -/
theorem exists_large_ball_cutoff (R : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ r : ℝ, 0 < r ∧ R < r ∧ ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall 0 (2 * r) ∧ (∀ x ∈ closedBall 0 r, χ x = 1) ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ β := by
  obtain ⟨b,hb,_,hone,hs,hrange,C,hC,hdb⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact_with_fderiv_bound
      (isCompact_closedBall (0 : E) 1) (isOpen_ball (x := (0 : E)) (ε := 2))
      (closedBall_subset_ball (by norm_num))
  let r := max 1 (max R (C / β)) + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left (1:ℝ) (max R (C/β))]
  have hR : R < r := by
    dsimp [r]
    linarith [(le_max_left R (C/β)).trans (le_max_right 1 (max R (C/β)))]
  have hCr : C * r⁻¹ ≤ β := by
    rw [← div_eq_mul_inv,div_le_iff₀ hr,← div_le_iff₀' hβ]
    dsimp [r]
    linarith [(le_max_right R (C/β)).trans (le_max_right 1 (max R (C/β)))]
  let L := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hnorm (x : E) : ‖L x‖ = ‖x‖/r := by
    simp [L, norm_smul, abs_of_pos hr,div_eq_mul_inv,mul_comm]
  refine ⟨r,hr,hR,b ∘ L,hb.comp L.contDiff, ?_, ?_, fun x => hrange (mem_range_self _), ?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hy := hs (subset_closure (show L x ∈ support b from hx))
    rw [mem_ball_zero_iff,hnorm,div_lt_iff₀ hr] at hy
    simpa only [mem_closedBall_zero_iff] using hy.le
  · intro x hx
    have hy : L x ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff,hnorm,div_le_iff₀ hr, one_mul]
      exact mem_closedBall_zero_iff.mp hx
    have h : b =ᶠ[𝓝 (L x)] 1 := nhds_le_nhdsSet hy hone
    exact h.eq_of_nhds
  · intro x
    rw [fderiv_comp x (hb.differentiable (by simp) (L x)) L.differentiableAt,L.fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply (mul_le_mul (hdb _) ?_ (norm_nonneg _) hC).trans hCr
    calc ‖L‖ = r⁻¹ * ‖ContinuousLinearMap.id ℝ E‖ := by
           simp [L, norm_smul, abs_of_pos hr]
         _ ≤ r⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
end RicciFlow.Analysis.Euclidean
