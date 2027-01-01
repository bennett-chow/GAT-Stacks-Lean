/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the scalar difference estimate to actual shrinking steps -/

noncomputable section
open Filter
open scoped Topology
namespace Metric

/-- One fixed sequence of clocks before the transverse width, offset and truncation. -/
def ScalarDifferenceBudget {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (s : ℝ) : Prop :=
  ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ (∀ i, 0 < q i) ∧
    ∃ ε : ℕ → ℕ → ℝ, (∀ L : ℕ, 0 < L → Tendsto (ε L) atTop (𝓝 0)) ∧
    ∃ (a : ℝ → ℝ) (b : ℝ) (c d : ℕ → ℝ → ℝ), 0 ≤ b ∧
    ∀ R : ℝ, 8 ≤ R → ∀ L : ℕ, 0 < L → ∀ K : ℝ, 1 ≤ K →
      ∀ᶠ i in atTop,
        let A := dist (γ s) (γ (s + L * Real.sqrt (q i))) / Real.sqrt (q i)
        (A - L) / 4 ≤ a R + b * ((L : ℝ) + 1) / R + c L R / K + d L R * K * ε L i

/-- Concavity absorbs the potential derivative in the signed scalar difference. -/
theorem scalar_difference_square :
    ∀ (v h B R PB PH θ θ' pB pH U U₀ K : ℝ),
    0 ≤ h → v ≤ Real.sqrt h → h = B - 2 * R - (PB + PH) / 2 → B ≤ 1 →
    0 ≤ θ → θ ≤ 1 → 0 < K → -(3 / (4 * K)) ≤ θ' → θ' ≤ 0 → |U| ≤ U₀ →
    θ * (v - B) + U * (θ' * pB) ≤ (1 - B) / 2 - θ * R -
      ((θ * PB + θ' * pB ^ 2) + (θ * PH + θ' * pH ^ 2)) / 4 + 3 * U₀ ^ 2 / (4 * K) := by
  intro v h B R PB PH θ θ' pB pH U U₀ K hh hv he hB hθ hθ1 hK hd hd0 hU
  have hfirst : v - B ≤ (1 - B) / 2 - R - (PB + PH) / 4 := by
    nlinarith [Real.sq_sqrt hh, sq_nonneg (Real.sqrt h - 1)]
  have hsecond : θ * ((1 - B) / 2) ≤ (1 - B) / 2 :=
    mul_le_of_le_one_left (by linarith) hθ1
  have hsq : U ^ 2 ≤ U₀ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg U) hU 2
  have hcost : -θ' * U ^ 2 ≤ 3 * U₀ ^ 2 / (4 * K) := by
    calc
      _ ≤ 3 / (4 * K) * U₀ ^ 2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hs := mul_nonpos_of_nonpos_of_nonneg hd0
    (add_nonneg (sq_nonneg (pB + 2 * U)) (sq_nonneg pH))
  linarith only [mul_le_mul_of_nonneg_left hfirst hθ, hsecond, hcost, hs]

private lemma choose_width (b η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 8 ≤ R ∧ 32 * b ≤ η * R := by
  refine ⟨max 8 (32 * b / η), le_max_left _ _, ?_⟩
  rw [mul_comm η]
  exact (div_le_iff₀ hη).mp (le_max_right _ _)

private lemma choose_offset (a η : ℝ) (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧ 16 * a ≤ η * L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * a / η)
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  rw [mul_comm η]
  apply (div_le_iff₀ hη).mp
  push_cast
  linarith

private lemma choose_truncation (c t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, 1 ≤ K ∧ c / K ≤ t / 16 := by
  let K := max 1 (16 * c / t)
  have hK : 1 ≤ K := le_max_left _ _
  have h := (div_le_iff₀ ht).mp (show 16 * c / t ≤ K from le_max_right _ _)
  exact ⟨K, hK, (div_le_iff₀ (show 0 < K by linarith)).mpr (by linarith)⟩

/-- The transverse width, offset and truncation may be chosen successively on one tail. -/
theorem selected_steps_of_difference_budget :
    ∀ {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (s : ℝ),
    ScalarDifferenceBudget γ s →
    ∀ η : ℝ, 0 < η → ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, 0 < t i) ∧
      ∀ᶠ i in atTop, dist (γ s) (γ (s + t i)) / t i ≤ 1 + η := by
  intro Z _ γ s h η hη
  obtain ⟨q, hq, hpos, ε, hε, a, b, c, d, hb, hbound⟩ := h
  obtain ⟨R, hR, hRη⟩ := choose_width b η hη
  obtain ⟨L, hL, hLη⟩ := choose_offset (a R) η hη
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : 0 < (L : ℝ) := by linarith
  obtain ⟨K, hK, hKη⟩ := choose_truncation (c L R) _ (mul_pos hη hl0)
  have hRcost : b * ((L : ℝ) + 1) / R ≤ η * L / 16 := by
    apply (div_le_iff₀ (by linarith : 0 < R)).mpr
    linarith only [mul_le_mul_of_nonneg_left hl hb, mul_le_mul_of_nonneg_right hRη hl0.le]
  have he : Tendsto (fun i => d L R * K * ε L i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hε L hL).const_mul (d L R * K)
  let t := fun i => L * Real.sqrt (q i)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hq.sqrt.const_mul (L : ℝ)
  have hp (i) : 0 < t i := mul_pos hl0 (Real.sqrt_pos.mpr (hpos i))
  refine ⟨t, ht, Eventually.of_forall hp, ?_⟩
  filter_upwards [hbound R hR L hL K hK,
    he.eventually_lt_const (show 0 < η * L / 16 by positivity)] with i hi hei
  have hv : dist (γ s) (γ (s + t i)) / Real.sqrt (q i) ≤ (1 + η) * L := by
    dsimp only at hi
    dsimp only [t]
    linarith only [hLη, hKη, hRcost, hi, hei]
  have ha : dist (γ s) (γ (s + t i)) / t i =
      dist (γ s) (γ (s + t i)) / Real.sqrt (q i) / L := by
    dsimp only [t]
    ring
  rw [ha]
  exact (div_le_iff₀ hl0).mpr hv

end Metric
end
