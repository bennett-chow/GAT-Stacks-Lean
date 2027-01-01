/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Strong convergence from variational energy increments

A bounded sequence whose squared increments are controlled by increments of a
fixed linear functional is Cauchy. Mutual eventual energy comparisons identify
the limits of two convergent sequences.
-/

open Filter Set
open scoped Topology

namespace InnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A bounded variational sequence with controlled energy increments is Cauchy. -/
theorem cauchySeq_of_energy_increments (u : ℕ → G) (F : G) (C : ℝ)
    (hbound : ∀ n, ‖u n‖ ≤ C)
    (henergy : ∀ n m, n ≤ m → ‖u m - u n‖ ^ 2 ≤ inner ℝ (u m - u n) F) :
    CauchySeq u := by
  let q : ℕ → ℝ := fun n => inner ℝ (u n) F
  have hmono : Monotone q := by
    intro n m hnm
    have h := henergy n m hnm
    rw [inner_sub_left] at h
    dsimp only [q]
    nlinarith [sq_nonneg ‖u m - u n‖]
  have hbounded : BddAbove (Set.range q) := by
    refine ⟨C * ‖F‖, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (real_inner_le_norm (u n) F).trans
      (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg F))
  have hq : CauchySeq q := (tendsto_atTop_ciSup hmono hbounded).cauchySeq
  rw [Metric.cauchySeq_iff'] at hq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  have h := henergy N n hn
  rw [inner_sub_left] at h
  have hqn := hN n hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hn))] at hqn
  rw [dist_eq_norm]
  dsimp only [q] at hqn
  nlinarith [norm_nonneg (u n - u N)]
end InnerProductSpace

namespace InnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private theorem limit_energy_comparison {u v : ℕ → G} {U V F : G}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (henergy : ∀ n, ∀ᶠ j in atTop, ‖v j - u n‖ ^ 2 ≤ inner ℝ (v j - u n) F) :
    ‖V - U‖ ^ 2 ≤ inner ℝ (V - U) F := by
  have hlim (n : ℕ) : ‖V - u n‖ ^ 2 ≤ inner ℝ (V - u n) F :=
    le_of_tendsto_of_tendsto ((hv.sub tendsto_const_nhds).norm.pow 2)
      ((hv.sub tendsto_const_nhds).inner tendsto_const_nhds) (henergy n)
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hu).norm.pow 2)
    ((tendsto_const_nhds.sub hu).inner tendsto_const_nhds) (Eventually.of_forall hlim)

/-- Mutual eventual energy comparisons force two strong limits to coincide. -/
theorem eq_of_cofinal_energy_comparison {u v : ℕ → G} {U V F : G}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (huv : ∀ n, ∀ᶠ j in atTop, ‖v j - u n‖ ^ 2 ≤ inner ℝ (v j - u n) F)
    (hvu : ∀ n, ∀ᶠ j in atTop, ‖u j - v n‖ ^ 2 ≤ inner ℝ (u j - v n) F) : U = V := by
  have h₁ := limit_energy_comparison hu hv huv
  have h₂ := limit_energy_comparison hv hu hvu
  rw [norm_sub_rev] at h₁
  rw [inner_sub_left] at h₁ h₂
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (U - V)]
end InnerProductSpace
