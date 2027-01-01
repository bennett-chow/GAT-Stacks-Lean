/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.HeatLagChart

/-! # Uniform outer and inner coordinate windows for an interval of heat scales -/
noncomputable section
open Set Metric Real TopologicalSpace
namespace RicciFlow.Geometry.Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The large affine image stays in a fixed calibrated ball, while a single open
neighborhood of its center lies in every affine image of the smaller ball. -/
theorem exists_uniform_affine_heat_window (p : V) (L : V ≃L[ℝ] V)
    {r d a b : ℝ} (hr : 0 < r) (hd : 0 < d) (ha : 0 < a)
    (hfit : sqrt b * ‖(L : V →L[ℝ] V)‖ * (2 * r) ≤ d) :
    ∃ U : Opens V, p ∈ U ∧ (U : Set V) ⊆ closedBall p d ∧
      ∀ τ ∈ Icc a b, ∀ hτ : 0 < τ,
        let A := heatChartAffine p L (sqrt τ) (sqrt_pos.mpr hτ)
        MapsTo A (closedBall (0 : V) (2 * r)) (closedBall p d) ∧
          (U : Set V) ⊆ A '' closedBall 0 (r/4) := by
  let M := ‖(L.symm : V →L[ℝ] V)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let d' := min d (sqrt a * (r/4) / M)
  have hd' : 0 < d' := lt_min hd (div_pos (mul_pos (sqrt_pos.mpr ha) (by positivity)) hM)
  refine ⟨⟨ball p d',isOpen_ball⟩,mem_ball_self hd',
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left ..)),?_⟩
  intro τ hτ hpos A
  constructor
  · intro x hx
    change dist (p + sqrt τ • L x) p ≤ d
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    calc sqrt τ * ‖L x‖ ≤ sqrt b * (‖(L : V →L[ℝ] V)‖ * (2 * r)) :=
          mul_le_mul (sqrt_le_sqrt hτ.2) (((L : V →L[ℝ] V).le_opNorm x).trans
            (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)))
            (norm_nonneg _) (sqrt_nonneg _)
         _ ≤ d := by rwa [← mul_assoc]
  · intro y hy
    refine ⟨A.symm y,?_,A.apply_symm_apply y⟩
    rw [mem_closedBall_zero_iff]
    change ‖L.symm ((sqrt τ)⁻¹ • (y-p))‖ ≤ r/4
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
    rw [← div_eq_inv_mul,div_le_iff₀ (sqrt_pos.mpr hpos)]
    have hy' : ‖y-p‖ ≤ sqrt a * (r/4) / M :=
      (show dist y p < d' from hy).le.trans (min_le_right _ _) |> (dist_eq_norm y p ▸ ·)
    have hbound := (le_div_iff₀ hM).mp hy'
    calc ‖L.symm (y-p)‖ ≤ ‖(L.symm : V →L[ℝ] V)‖ * ‖y-p‖ := (L.symm : V →L[ℝ] V).le_opNorm _
         _ ≤ M * ‖y-p‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
         _ = ‖y-p‖ * M := mul_comm _ _
         _ ≤ sqrt a * (r/4) := hbound
         _ ≤ (r/4) * sqrt τ := by
           rw [mul_comm (r/4)]
           exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt hτ.1) (by positivity)
end RicciFlow.Geometry.Metric
