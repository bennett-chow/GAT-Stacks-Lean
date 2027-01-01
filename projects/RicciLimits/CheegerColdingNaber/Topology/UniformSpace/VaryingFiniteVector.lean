/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite scalar uniform convergence gives actual Euclidean vector convergence. -/
noncomputable section
open Filter
open scoped Topology
namespace Metric

/-- Uniform convergence of each finite coordinate through varying source maps
implies uniform convergence of the entire actual Euclidean vector. -/
theorem varying_finite_vector_uniform {k : ℕ} {X : ℕ → Type*}
    (f g : ∀ i, X i → Fin k → ℝ)
    (h : ∀ α, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |f i x α - g i x α| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x,
      ‖WithLp.toLp 2 (f i x) - WithLp.toLp 2 (g i x)‖ < ε := by
  intro ε hε
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap
  let δ := ε / (‖T‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hall : ∀ᶠ i in atTop, ∀ α, ∀ x, |f i x α - g i x α| < δ :=
    eventually_all.mpr fun α => h α δ hδ
  filter_upwards [hall] with i hi
  intro x
  have hn : ‖f i x - g i x‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
    intro α
    exact (hi α x).le
  change ‖T (f i x - g i x)‖ < ε
  apply (T.le_opNorm _).trans_lt
  apply (mul_le_mul_of_nonneg_left hn (norm_nonneg T)).trans_lt
  dsimp [δ]
  have hp : 0 < ‖T‖ + 1 := by positivity
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  nlinarith
end Metric
