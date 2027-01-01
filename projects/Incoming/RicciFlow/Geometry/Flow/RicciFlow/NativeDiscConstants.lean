/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTransfer

/-! # Uniform choices for all projected sheets -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Strengthen the two contact inequalities by the requirements
at the outer radius c q^p. This choice is independent of q. -/
def nativeDiscParameters (m p : ℕ) (K A b C M d κ c : ℝ) : Prop :=
  nativeDiscChoices m K A b C M d ∧ 2 * (p : ℝ) ≤ A * κ ∧ b ^ m * M ≤ K * c ^ 2

/-- Choose the parameters before the chart point, clock and ε.
The last estimate controls the entire moving radius boundary. -/
def nativeDiscConstantsContract : Prop :=
  ∀ (m p : ℕ) (b C M d κ c : ℝ), 1 ≤ m → 0 ≤ C → 0 ≤ M → 0 < κ → 0 < c →
    (∃ K A, nativeDiscParameters m p K A b C M d κ c) ∧
    ∀ K A, nativeDiscParameters m p K A b C M d κ c →
      ∀ q t u : ℝ, q ∈ Ioc (0 : ℝ) 1 → t ∈ Ioc (0 : ℝ) b → 1 - κ * Real.log q ≤ u →
        1 ≤ u ∧ M ≤ Real.exp (Real.log K - m * Real.log t + A * (u + Real.log u)) *
          (c * q ^ p) ^ 2

private theorem uniform_choices (m p : ℕ) (b C M d κ c : ℝ) (hm : 1 ≤ m) (hc : 0 ≤ C)
    (hM : 0 ≤ M) (hκ : 0 < κ) (hr : 0 < c) :
    ∃ K A, nativeDiscParameters m p K A b C M d κ c := by
  let A := max (max 2 d) (2 * p / κ)
  have h₂ : 2 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hd : d ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have ha : 2 * p ≤ A * κ := (div_le_iff₀ hκ).mp (le_max_right _ _)
  let J := max 0 (8 * A * m * C * M)
  let F := max (4 * (1 + A * M) * C * b) (b ^ m * M / c ^ 2)
  obtain ⟨K, hK⟩ := exists_gt (max J F)
  have h₁ := (le_max_left J F).trans_lt hK
  have h₃ := (le_max_right J F).trans_lt hK
  exact ⟨K, A, ⟨hm, (le_max_left _ _).trans_lt h₁, h₂, hd, hc, hM,
    (le_max_right _ _).trans h₁.le, (le_max_left _ _).trans_lt h₃⟩, ha,
    (div_le_iff₀ (sq_pos_of_pos hr)).mp ((le_max_right _ _).trans h₃.le)⟩

private theorem height_power (p : ℕ) (q κ A u : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1)
    (hk : 0 < κ) (ha : 2 ≤ A) (hp : 2 * (p : ℝ) ≤ A * κ)
    (hu : 1 - κ * Real.log q ≤ u) :
    1 ≤ u ∧ 1 ≤ Real.exp (A * (u + Real.log u)) * (q ^ p) ^ 2 := by
  have hl := Real.log_nonpos hq.1.le hq.2
  have h₁ : 1 ≤ u := by linarith only [hu, mul_nonpos_of_nonneg_of_nonpos hk.le hl]
  have hA : 0 ≤ A := by linarith
  refine ⟨h₁, ?_⟩
  have he : 0 ≤ A * (u + Real.log u) + Real.log ((q ^ p) ^ 2) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonpos_right hp hl, mul_le_mul_of_nonneg_left hu hA,
      mul_nonneg hA (Real.log_nonneg h₁), hA]
  simpa only [Real.exp_zero, Real.exp_add, Real.exp_log (pow_pos (pow_pos hq.1 p) 2)] using
    Real.exp_le_exp.mpr he

/-- The loss of q at the boundary is paid before maximizing.
No derivative of q or estimate on a moving contact is used. -/
theorem native_disc_constants : nativeDiscConstantsContract := by
  intro m p b C M d κ c hm hc hM hk hr
  refine ⟨uniform_choices m p b C M d κ c hm hc hM hk hr, ?_⟩
  rintro K A ⟨h, hp, hb⟩ q t u hq ht hu
  obtain ⟨h₁, h₂⟩ := height_power p q κ A u hq hk h.2.2.1 hp hu
  refine ⟨h₁, ?_⟩
  have hK := h.2.1
  have h₃ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 m) hM).trans hb
  rw [← Real.log_pow, Real.exp_add, Real.exp_sub, Real.exp_log hK, Real.exp_log (pow_pos ht.1 m),
    mul_pow]
  calc
    _ ≤ K * c ^ 2 / t ^ m := (le_div_iff₀ (pow_pos ht.1 m)).mpr ((mul_comm _ _).le.trans h₃)
    _ ≤ K * c ^ 2 / t ^ m * (Real.exp (A * (u + Real.log u)) * (q ^ p) ^ 2) :=
      le_mul_of_one_le_right (div_nonneg (by positivity) (pow_pos ht.1 m).le) h₂
    _ = _ := by ring

end DifferentialGeometry.PDE.RicciFlow
end
