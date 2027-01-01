/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A flat rank-one target at one implicit elliptic step

Write S for the trace of the flat form. Contract the old lower bound
against the new inverse in its one distinguished direction. No inverse
of the old form occurs. The pole is removed at fixed step and smoothing.
-/

open Filter
open scoped Topology

namespace Real

/-- Scalar hypotheses on the regular locus for the flat trace calculation.
Q is the old form and T the reference form, both evaluated on the metric
dual of the flat covector. The logarithmic trace has Laplacian L. -/
def FlatTraceComparison {X : Type*} (h A e c : ℝ) (S : X → ℝ) : Prop :=
  (∀ x, 0 < S x) ∧
  ∃ (Q T L ψ : X → ℝ) (B : ℝ),
    (∀ x, ψ x ≤ 0) ∧
    (∀ x, A * S x ^ 2 - e * T x ≤ Q x) ∧
    (∀ x, c * T x ≤ S x) ∧
    (∀ x, (Q x / S x - 1) / h ≤ L x) ∧
    ∀ δ : ℝ, 0 < δ → ∃ y, L y ≤ δ * B ∧
      ∀ x, log (S x) + δ * ψ x ≤ log (S y) + δ * ψ y

/-- The term from the pole disappears for each fixed comparison point.
The constant B can depend on this elliptic problem. -/
theorem FlatTraceComparison.trace_le {X : Type*} {S : X → ℝ} {h A e c : ℝ}
    (data : FlatTraceComparison h A e c S) (hh : 0 < h) (ha : 0 < A)
    (he : 0 ≤ e) (hc : 0 < c) (x : X) :
    A * S x ≤ 1 + e / c := by
  obtain ⟨pos, Q, T, L, ψ, B, pole, old, ref, lap, contact⟩ := data
  have t : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have lhs : Tendsto (fun δ => A * exp (log (S x) + δ * ψ x)) (𝓝[>] 0)
      (𝓝 (A * S x)) := by
    simpa [Function.comp_def, exp_log (pos x)] using
      ((continuous_exp.tendsto _).comp ((t.mul_const (ψ x)).const_add (log (S x)))).const_mul A
  have rhs : Tendsto (fun δ => 1 + e / c + h * (δ * B)) (𝓝[>] 0) (𝓝 (1 + e / c)) := by
    simpa using (((t.mul_const B).const_mul h).const_add (1 + e / c))
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨y, err, maxim⟩ := contact δ hδ
  have lower := (maxim x).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (le_of_lt hδ) (pole y)))
  have at_y : exp (log (S x) + δ * ψ x) ≤ S y := by
    simpa [exp_log (pos y)] using exp_le_exp.mpr lower
  refine (mul_le_mul_of_nonneg_left at_y ha.le).trans ?_
  have loss : e * T y ≤ e / c * S y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left (ref y) he]
  have hi := (div_le_iff₀ hh).mp ((lap y).trans err)
  have hq := (div_le_iff₀ (pos y)).mp (show Q y / S y ≤ 1 + δ * B * h by linarith)
  apply le_of_mul_le_mul_right _ (pos y)
  linarith [old y]

/-- Convert a dual norm estimate to domination in every vector direction.
Z is the squared modulus of the flat component, G the new squared norm.
The second inequality retains the loss in additive form for passing to currents. -/
theorem rank_one_dominates {A S e Z G : ℝ} (ha : 0 < A) (he : 0 ≤ e)
    (hz : 0 ≤ Z) (hg : 0 ≤ G) (dual : Z ≤ S * G) (trace : A * S ≤ 1 + e) :
    A / (1 + e) * Z ≤ G ∧ A * Z - e * (A * Z) ≤ G := by
  have step : A * Z ≤ (1 + e) * G := by
    linarith [mul_le_mul_of_nonneg_left dual ha.le, mul_le_mul_of_nonneg_right trace hg]
  have pos : 0 < 1 + e := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    linarith
  · apply le_of_mul_le_mul_right _ pos
    linarith [mul_nonneg (sq_nonneg e) (mul_nonneg ha.le hz)]

end Real
