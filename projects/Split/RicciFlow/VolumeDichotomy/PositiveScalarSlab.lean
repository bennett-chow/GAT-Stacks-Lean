/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarWorldlineControl

/-! # Uniform short forward scalar control from one actual initial bound -/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy

/-- A positive common time can be chosen from the actual ODE coefficient and
initial scalar bound, also staying inside a prescribed positive time window. -/
theorem exists_pos_short_scalar_time {h C K : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ε < h ∧ C * ε * K ≤ 1 / 2 := by
  let δ := (2 * (C * K + 1))⁻¹
  have hden : 0 < 2 * (C * K + 1) := by nlinarith [mul_nonneg hC hK]
  have hδ : 0 < δ := inv_pos.mpr hden
  have hshort : C * δ * K ≤ 1 / 2 := by
    dsimp [δ]
    rw [← div_eq_mul_inv, div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hC hK]
  refine ⟨min (h / 2) δ, lt_min (by linarith) hδ, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC) hK).trans hshort

/-- All already existing nonnegative scalar worldlines remain uniformly
bounded on a common short right slab from a bound on the initial slice alone. -/
theorem scalar_worldlines_bounded_forward_of_initial_bound
    {X : Type*} (S : X → ℝ → ℝ) {ε C K : ℝ} (_hε : 0 ≤ ε) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hshort : C * ε * K ≤ 1 / 2)
    (hc : ∀ x, ContinuousOn (S x) (Icc 0 ε))
    (hS : ∀ x r, r ∈ Icc 0 ε → 0 ≤ S x r)
    (hd : ∀ x r, r ∈ Ioo 0 ε →
      DifferentiableAt ℝ (S x) r ∧ |deriv (S x) r| ≤ C * (S x r) ^ 2)
    (hstart : ∀ x, S x 0 ≤ K) :
    ∀ x r, r ∈ Icc 0 ε → S x r ≤ 2 * K := by
  intro x r hr
  have hsub : Icc 0 r ⊆ Icc 0 ε := Icc_subset_Icc le_rfl hr.2
  have hshortR : C * (r - 0) * K ≤ 1 / 2 := by
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 hC) hK).trans hshort
  exact (scalar_worldline_doubling hr.1 hC ((hc x).mono hsub)
    (fun t ht => hS x t (hsub ht))
    (fun t ht => hd x t ⟨ht.1, ht.2.trans_le hr.2⟩) hshortR).1 (hstart x)
end RicciFlow.VolumeDichotomy
