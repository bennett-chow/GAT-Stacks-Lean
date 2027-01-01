/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ExplicitDistanceExpansionBudgets
import RicciFlow.Bamler.Structure.ExplicitShortDistanceThresholdAllDimensions
import RicciFlow.Bamler.Structure.DistanceExpansionCoefficientContinuityAllDimensions

/-! # Positive explicit iteration thresholds and compact bounds in every dimension -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace RicciFlow.Bamler.Structure

private theorem short_threshold_pos (n : ℕ) (Y D : ℝ) {β : ℝ}
    (hβ : 0 < β) : 0 < explicitDistanceExpansionShortThreshold n Y D β := by
  exact (explicitShortDistanceExpansionThreshold_spec_all_dimensions n Y (3 * β / 4)
    (div_pos hβ (by norm_num))
    (add_pos_of_nonneg_of_pos (distanceExpansionTerminalBudget β).coe_nonneg (by norm_num))
    (distanceExpansionTransportBudget D β) (distanceExpansionTerminalBudget β)).1

private theorem iterated_threshold_antitone (n : ℕ) (Y D β : ℝ) :
    Antitone (explicitDistanceExpansionIteratedThreshold n Y D β) := by
  apply antitone_nat_of_succ_le
  intro k
  exact min_le_left _ _

/-- Every finite minimum is positive and controls each actual updated short-step budget. -/
theorem explicitDistanceExpansionIteratedThreshold_spec_all_dimensions (n : ℕ)
    (Y D : ℝ) {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    0 < explicitDistanceExpansionIteratedThreshold n Y D β N ∧
      explicitDistanceExpansionIteratedThreshold n Y D β N ≤ β / 8 ∧
      ∀ k < N, explicitDistanceExpansionIteratedThreshold n Y D β N ≤
        explicitDistanceExpansionShortThreshold n Y (distanceExpansionIteratedBound n Y D β k) β
    := by
  have hpositive : 0 < explicitDistanceExpansionIteratedThreshold n Y D β N := by
    induction N with
    | zero => exact div_pos hβ (by norm_num)
    | succ N ih => exact lt_min ih (short_threshold_pos n Y _ hβ)
  refine ⟨hpositive, (iterated_threshold_antitone n Y D β) (Nat.zero_le N), ?_⟩
  intro k hk
  exact ((iterated_threshold_antitone n Y D β) (Nat.succ_le_of_lt hk)).trans
    (min_le_right _ _)

private theorem continuous_short_threshold (n : ℕ) :
    ContinuousOn
      (fun z : ℝ × ℝ × ℝ => explicitDistanceExpansionShortThreshold n z.1 z.2.1 z.2.2)
      {z | 0 < z.2.2} := by
  unfold explicitDistanceExpansionShortThreshold
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hβ : Continuous (fun z : {z : ℝ × ℝ × ℝ // 0 < z.2.2} => z.1.2.2) := by fun_prop
  have hi : Continuous (fun z : {z : ℝ × ℝ × ℝ // 0 < z.2.2} => z.1.2.2⁻¹) :=
    hβ.inv₀ (fun z => z.2.ne')
  have hL : Continuous (fun z : {z : ℝ × ℝ × ℝ // 0 < z.2.2} =>
      (distanceExpansionTerminalBudget z.1.2.2 : ℝ)) := by
    change Continuous (fun z : {z : ℝ × ℝ × ℝ // 0 < z.2.2} => 8 * z.1.2.2⁻¹ ^ 2)
    exact continuous_const.mul (hi.pow 2)
  have hD : Continuous (fun z : {z : ℝ × ℝ × ℝ // 0 < z.2.2} =>
      (distanceExpansionTransportBudget z.1.2.1 z.1.2.2 : ℝ)) := by
    change Continuous (fun z : {z : ℝ × ℝ × ℝ // 0 < z.2.2} =>
      2 * |z.1.2.1| / Real.sqrt z.1.2.2)
    exact (continuous_const.mul (by fun_prop)).div hβ.sqrt
      (fun z => (Real.sqrt_pos.mpr z.2).ne')
  exact continuous_explicitShortDistanceExpansionThreshold_all_dimensions n (by fun_prop)
    (hβ.div_const 4) (hL.add continuous_const) ((continuous_const.mul hβ).div_const 4)
    hD hL (fun z => div_pos z.2 (by norm_num)) (fun z => by
      exact add_pos_of_nonneg_of_pos (distanceExpansionTerminalBudget z.1.2.2).coe_nonneg
        (by norm_num))

/-- A fixed number of updated thresholds varies jointly with the original parameters. -/
theorem continuousOn_explicitDistanceExpansionIteratedThreshold_all_dimensions (n : ℕ) (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      explicitDistanceExpansionIteratedThreshold n z.1 z.2.1 z.2.2 N) {z | 0 < z.2.2} := by
  induction N with
  | zero =>
    simp only [explicitDistanceExpansionIteratedThreshold]
    fun_prop
  | succ N ih =>
    exact ih.inf ((continuous_short_threshold n).comp
      (continuous_fst.continuousOn.prodMk
        ((continuousOn_distanceExpansionIteratedBound_all_dimensions n N).prodMk
          continuous_snd.snd.continuousOn)) (fun z hz => hz))

/-- The actual ceiling-indexed choice has a positive lower bound on compact budgets. -/
theorem exists_uniform_explicitDistanceExpansionThreshold_on_isCompact_all_dimensions
    (n : ℕ) {B : Set (ℝ × ℝ × ℝ)} (hB : IsCompact B)
    (hpos : B ⊆ {z | 0 < z.2.2}) :
    ∃ δ₀ > 0, ∀ z ∈ B, δ₀ ≤ explicitDistanceExpansionThreshold n z.1 z.2.1 z.2.2 := by
  have hi : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.2⁻¹) B :=
    continuous_snd.snd.continuousOn.inv₀ (fun z hz => (hpos hz).ne')
  have hc : ContinuousOn (fun z : ℝ × ℝ × ℝ => 2 * z.2.2⁻¹ ^ 2) B :=
    continuousOn_const.mul (hi.pow 2)
  obtain ⟨a, ha⟩ := hB.bddAbove_image hc
  obtain ⟨δ₀, hδ₀, hu⟩ := hB.exists_forall_le'
    ((continuousOn_explicitDistanceExpansionIteratedThreshold_all_dimensions n (⌈a⌉₊ + 1)).mono
      hpos)
    (fun z hz => (explicitDistanceExpansionIteratedThreshold_spec_all_dimensions n z.1 z.2.1
      (hpos hz) (⌈a⌉₊ + 1)).1)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro z hz
  have hcount : distanceExpansionStepCount z.2.2 ≤ ⌈a⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.ceil_mono (ha ⟨z, hz, rfl⟩)) 1
  exact (hu z hz).trans ((iterated_threshold_antitone n z.1 z.2.1 z.2.2) hcount)

end RicciFlow.Bamler.Structure
