/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Automatic metric comparison near a Euclidean coefficient limit -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth coefficient convergence to Euclidean supplies the half-to-double
metric comparison on every strictly interior closed ball. -/
theorem eventually_half_double_of_euclidean_coefficients
    (g : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) {r R : ℝ} (hrR : r < R)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R) g
      (fun _ => innerSL ℝ (E := E))) :
    ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : E) r, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g i x v v ∧ g i x v v ≤ 2 * ‖v‖ ^ 2 := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc := tendstoUniformlyOn_of_cPConvergence
    (hconv (Metric.closedBall (0 : E) r) (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball hrR) 0)
  have ht := Metric.tendstoUniformlyOn_iff.mp hc (1 / 2) (by norm_num)
  filter_upwards [ht] with i hi x hx v
  have hd : ‖g i x - B‖ ≤ (1 / 2 : ℝ) := by
    have h := (hi x hx).le
    simpa only [dist_eq_norm, norm_sub_rev] using h
  have hv := (g i x - B).le_opNorm₂ v v
  have heval : (g i x - B) v v = g i x v v - ‖v‖ ^ 2 := by
    change g i x v v - inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq]
  rw [heval, Real.norm_eq_abs] at hv
  have hb : ‖g i x - B‖ * ‖v‖ * ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (norm_nonneg v)) (norm_nonneg v)
  have hh := abs_le.mp (hv.trans hb)
  constructor <;> nlinarith [sq_nonneg ‖v‖]

end RicciFlow.Geometry.Exponential
