/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Freezing a parameter in a product elliptic equation

Compare with a spatial solution plus a scalar multiple of a fixed function
on the parameter curve. The function can be the squared chord distance.
-/

open Filter
open scoped Topology

namespace Real

/-- Logarithmic error in the normalized product determinant. -/
theorem flat_log_bound {M D k : ℝ} (hm : 2 * D < M) (hk : |k| ≤ D) :
    0 < 1 + k / M ∧ |log (1 + k / M)| ≤ 2 * D / M := by
  have hd := (abs_nonneg k).trans hk
  have pos : 0 < M := by linarith
  have small : D / M < 1 / 2 := (div_lt_iff₀ pos).mpr (by linarith)
  have hq : |k / M| ≤ D / M := by
    rw [abs_div, abs_of_pos pos]
    exact div_le_div_of_nonneg_right hk pos.le
  obtain ⟨lo, hi⟩ := abs_le.mp hq
  have h : 1 / 2 < 1 + k / M := by linarith
  have hp : 0 < 1 + k / M := by linarith
  have hd' := div_nonneg hd pos.le
  rw [mul_div_assoc]
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (one_sub_inv_le_log_of_pos hp)
    have bound : (1 + k / M)⁻¹ ≤ 1 + 2 * (D / M) := by
      rw [inv_eq_one_div, div_le_iff₀ hp]
      nlinarith
    linarith
  · linarith [log_le_sub_one_of_pos hp]

variable {X Z : Type*} {h M L B : ℝ} {ρ κ : Z → Z → ℝ} {V W w : X → Z → ℝ}

/-- The part of comparison used here. The frozen candidate is the spatial
solution w at z₀ plus d + tρ. The flat complex Hessian of ρ is κ.
The residual is measured after cancelling the spatial equation. -/
def HasSeparatedComparison (h M : ℝ) (ρ κ : Z → Z → ℝ) (V W w : X → Z → ℝ) : Prop :=
  ∀ (z₀ : Z) (d t : ℝ), (∀ z, 0 < 1 + t * κ z₀ z / M) →
    ((∀ x z, 2 * h * log (1 + t * κ z₀ z / M) ≤ d + t * ρ z₀ z + V x z₀ - V x z) →
      ∀ x z, W x z ≤ w x z₀ + d + t * ρ z₀ z) ∧
    ((∀ x z, d + t * ρ z₀ z + V x z₀ - V x z ≤ 2 * h * log (1 + t * κ z₀ z / M)) →
      ∀ x z, w x z₀ + d + t * ρ z₀ z ≤ W x z)

/-- One pair of barriers works for all spatial points and all centers.
Fix the tolerance before increasing the flat scale. -/
theorem HasSeparatedComparison.error (comp : HasSeparatedComparison h M ρ κ V W w)
    (hh : 0 < h) (hl : 0 ≤ L) (zero : ∀ z, ρ z z = 0) (curv : ∀ z y, |κ z y| ≤ B)
    (modulus : ∀ x z y, (V x y - V x z) ^ 2 ≤ L * ρ z y)
    {ε : ℝ} (he : 0 < ε) (hm : 2 * (L / (4 * ε) * B) < M) (x : X) (z₀ : Z) :
    |W x z₀ - w x z₀| ≤ ε + 4 * h * (L / (4 * ε) * B) / M := by
  let t := L / (4 * ε)
  let D := t * B
  let d := ε + 4 * h * D / M
  have ht : 0 ≤ t := by unfold t; positivity
  have cost (y : X) (z : Z) : |V y z - V y z₀| ≤ ε + t * ρ z₀ z := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ε by positivity)
    have id : 4 * ε * (t * ρ z₀ z) = L * ρ z₀ z := by
      unfold t
      field_simp
    rw [mul_add, id]
    nlinarith [sq_nonneg (|V y z - V y z₀| - 2 * ε), sq_abs (V y z - V y z₀),
      modulus y z₀ z]
  have bound (z : Z) : |t * κ z₀ z| ≤ D := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (curv z₀ z) ht
  have plus (z : Z) := flat_log_bound hm (bound z)
  have minus (z : Z) := flat_log_bound hm
    (show |-t * κ z₀ z| ≤ D by rw [neg_mul, abs_neg]; exact bound z)
  have scale : 2 * h * (2 * D / M) = 4 * h * D / M := by ring
  have upper := (comp z₀ d t (fun z => (plus z).1)).1
  have lower := (comp z₀ (-d) (-t) (fun z => (minus z).1)).2
  have top : W x z₀ ≤ w x z₀ + d + t * ρ z₀ z₀ := by
    apply upper
    intro y z
    have p : log (1 + t * κ z₀ z / M) ≤ 2 * D / M := (abs_le.mp (plus z).2).2
    unfold d
    linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ 2 * h by positivity),
      (abs_le.mp (cost y z)).2]
  have bot : w x z₀ + -d + -t * ρ z₀ z₀ ≤ W x z₀ := by
    apply lower
    intro y z
    have p : -(2 * D / M) ≤ log (1 + -t * κ z₀ z / M) := (abs_le.mp (minus z).2).1
    unfold d
    linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ 2 * h by positivity),
      (abs_le.mp (cost y z)).1]
  rw [zero, mul_zero, add_zero] at top bot
  change |W x z₀ - w x z₀| ≤ d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform freezing as the flat scale grows. Comparison need only
hold eventually, and no derivative of the input family is required. -/
theorem tendstoUniformly_of_separated_comparison {W : ℝ → X → Z → ℝ}
    (comp : ∀ᶠ M in atTop, HasSeparatedComparison h M ρ κ V (W M) w)
    (hh : 0 < h) (hl : 0 ≤ L) (zero : ∀ z, ρ z z = 0) (curv : ∀ z y, |κ z y| ≤ B)
    (modulus : ∀ x z y, (V x y - V x z) ^ 2 ≤ L * ρ z y) :
    TendstoUniformly (fun M => Function.uncurry (W M)) (Function.uncurry w) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  let ε := δ / 2
  have he : 0 < ε := half_pos hδ
  let D := L / (4 * ε) * B
  have t : Tendsto (fun M : ℝ => 4 * h * D / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [comp, eventually_gt_atTop (2 * D), t.eventually (gt_mem_nhds he)]
    with M c hM small
  rintro ⟨x, z⟩
  rw [dist_comm, Real.dist_eq]
  exact (c.error hh hl zero curv modulus he hM x z).trans_lt
    (by change ε + 4 * h * D / M < δ; change 4 * h * D / M < ε at small; unfold ε at *; linarith)

end Real
