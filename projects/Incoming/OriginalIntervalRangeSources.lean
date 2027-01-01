/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntervalRange
import OriginalQuotientSourceSources

/-! # A measure-independent mean-zero bound -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The constant comes from the original chart radii alone.
This estimate allows a different mean measure for every scalar. -/
def nativeChartMeanBoundContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [PreconnectedSpace M] [MeasurableSpace M]
    {N : ℕ} (a : Fin N → E) (r : Fin N → ℝ) (p : Fin N → E → M),
    let U := fun i => Metric.ball (a i) (r i)
    (∀ i, 0 < r i) → (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (ν : Measure M) [IsFiniteMeasure ν], 0 < ν.real univ →
      ∀ (w : M → ℝ) (D : ℝ), 0 ≤ D → Continuous w → Integrable w ν →
      (∫ y, w y ∂ν) = 0 →
      (∀ i, ∀ z ∈ U i, DifferentiableAt ℝ (w ∘ p i) z ∧
        ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ (w ∘ p i) z v‖ ≤ D) →
      ∀ y, ‖w y‖ ≤ A * D

/-- Use the mean value inequality on each ball, then integrate
the global oscillation bound against the given mean measure. -/
theorem native_chart_mean_bound : nativeChartMeanBoundContract := by
  intro E _ _ M _ _ _ N a r p U hr hcov
  let A := max 1 (∑ i, 2 * r i)
  refine ⟨A, le_max_left _ _, ?_⟩
  intro ν _ hν w D hd hw hi hm hj
  let c := fun i => w (p i (a i))
  have hc (y : M) : ∃ i, |w y - c i| ≤ r i * D := by
    obtain ⟨i, z, hz, rfl⟩ := hcov y
    have hg (x) (hx : x ∈ U i) : ‖fderiv ℝ (w ∘ p i) x‖ ≤ D :=
      ContinuousLinearMap.opNorm_le_of_unit_norm hd (fun v hv => (hj i x hx).2 v hv.le)
    have h := (convex_ball (a i) (r i)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := w ∘ p i) (fun x hx => (hj i x hx).1) hg
      (Metric.mem_ball_self (hr i)) hz
    have hdist : ‖z - a i‖ ≤ r i := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le
    refine ⟨i, ?_⟩
    rw [← Real.norm_eq_abs, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left hdist hd)
  have hosc (x y) : w x - w y ≤ A * D := by
    have h := native_interval_range M c (fun i => r i * D) w hw
      (fun i => mul_nonneg (hr i).le hd) hc x y
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hd))
    rw [Finset.sum_mul]
    simp only [mul_assoc]
    exact le_rfl
  intro y
  have hu := integral_mono (integrable_const (μ := ν) (w y - A * D)) hi
    (fun x => by linarith only [hosc y x])
  have hl := integral_mono hi (integrable_const (μ := ν) (w y + A * D))
    (fun x => by linarith only [hosc x y])
  rw [integral_const, hm, smul_eq_mul] at hu
  rw [integral_const, hm, smul_eq_mul] at hl
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · by_contra! h
    exact (not_lt.mpr hl) (mul_neg_of_pos_of_neg hν (by linarith))
  · by_contra! h
    exact (not_lt.mpr hu) (mul_pos hν (by linarith))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_mean_bound))

end DifferentialGeometry.PDE.RicciFlow
end
