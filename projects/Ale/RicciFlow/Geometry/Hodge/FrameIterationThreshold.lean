/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCorrectionConstants
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FunProp

/-!
# A numeric positive threshold for the actual coframe iteration

Fixing the metric budget eta=1/4 fixes Q=exp(1), the transferred scalar
constants, and both actual correction constants before any manifold is chosen.
The five smallness expressions are continuous and vanish at zero. A common
neighborhood and half its radius give one positive closed-interval threshold.

This purely numeric existence needs no sign or exponent assumptions on the
fixed scalar parameters. Those remain in the geometric analytic theorems.
No estimate on a future iterate or limiting object is assumed.
-/
noncomputable section
open Filter
open scoped Topology
namespace DifferentialGeometry.Geometry.Hodge.Frame
/-- A positive torsion threshold satisfies all analytic and iteration smallness
conditions, with constants fixed before the manifold is chosen. -/
theorem exists_pos_coframe_iteration_threshold (dimension : ℕ) (C₀ S₀ κ : ℝ) :
    let Q := Real.exp 1
    let P := C₀ * Q ^ (dimension + 1)
    let c := Q ^ dimension
    let S := S₀ * c ^ κ⁻¹ * c * (1 + Q)
    let Kσ := coframeCorrectionSupConstant dimension P S κ
    let Kρ := coframeResidualSupConstant dimension P S κ
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      2 * t ≤ 1 ∧
      9 * (3 * (dimension : ℝ) ^ 4 + (dimension : ℝ) ^ 6) * (2 * t) ^ 2 * P ≤ 1 / 2 ∧
      36 * (5 * (dimension : ℝ) ^ 5 + (dimension : ℝ) ^ 6) * (2 * t) ^ 2 *
        (8 * (P + 1)) ≤ 1 / 2 ∧
      4 * (48 * (Kσ + Kρ)) * t ≤ Real.log 2 ∧
      4 * (48 * (Kσ + Kρ)) * t ≤ 1 / 4 := by
  intro Q P c S Kσ Kρ
  have near {f : ℝ → ℝ} (hf : Continuous f) (hz : f 0 = 0)
      {a : ℝ} (ha : 0 < a) : ∀ᶠ t in 𝓝 0, f t < a := by
    exact (hf.tendsto 0).eventually
      (eventually_lt_nhds (show f 0 < a by rwa [hz]))
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, 2 * t < 1 :=
    near (by fun_prop) (by ring) zero_lt_one
  have h2 : ∀ᶠ t : ℝ in 𝓝 0,
      9 * (3 * (dimension : ℝ) ^ 4 + (dimension : ℝ) ^ 6) * (2 * t) ^ 2 * P < 1 / 2 :=
    near (by fun_prop) (by ring) (by norm_num)
  have h3 : ∀ᶠ t : ℝ in 𝓝 0,
      36 * (5 * (dimension : ℝ) ^ 5 + (dimension : ℝ) ^ 6) * (2 * t) ^ 2 *
        (8 * (P + 1)) < 1 / 2 := near (by fun_prop) (by ring) (by norm_num)
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, 4 * (48 * (Kσ + Kρ)) * t < Real.log 2 :=
    near (by fun_prop) (by ring) (Real.log_pos (by norm_num))
  have h5 : ∀ᶠ t : ℝ in 𝓝 0, 4 * (48 * (Kσ + Kρ)) * t < 1 / 4 :=
    near (by fun_prop) (by ring) (by norm_num)
  have hall : ∀ᶠ t : ℝ in 𝓝 0,
      2 * t < 1 ∧
      9 * (3 * (dimension : ℝ) ^ 4 + (dimension : ℝ) ^ 6) * (2 * t) ^ 2 * P < 1 / 2 ∧
      36 * (5 * (dimension : ℝ) ^ 5 + (dimension : ℝ) ^ 6) * (2 * t) ^ 2 *
        (8 * (P + 1)) < 1 / 2 ∧
      4 * (48 * (Kσ + Kρ)) * t < Real.log 2 ∧
      4 * (48 * (Kσ + Kρ)) * t < 1 / 4 := by
    filter_upwards [h1, h2, h3, h4, h5] with t ht1 ht2 ht3 ht4 ht5
    exact ⟨ht1, ht2, ht3, ht4, ht5⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ / 2, by positivity, ?_⟩
  intro t ht hε
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]
    linarith
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := hd hdist
  exact ⟨ht1.le, ht2.le, ht3.le, ht4.le, ht5.le⟩
end DifferentialGeometry.Geometry.Hodge.Frame
