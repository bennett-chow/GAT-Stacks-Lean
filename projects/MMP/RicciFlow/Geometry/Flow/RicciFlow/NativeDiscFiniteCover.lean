/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscBarrierContinuity

/-! # One exponent from compact projection coverage -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Choose a positive threshold locally on the compact
ambient space. The tests indexed by Z may live over just
the regular open set and need no compactness or topology. -/
def nativeDiscFiniteCoverContract : Prop :=
  ∀ {X α Z : Type*} [TopologicalSpace X] [CompactSpace X]
    (d : α → X → ℝ) (π : Z → X) (L h g : Z → ℝ),
    (∀ i, Continuous (d i)) → (∀ x, ∃ i, 0 < d i x) →
    (∀ z, 1 ≤ L z) → (∀ z, 0 ≤ h z) →
    (∀ i, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∃ C D k b : ℝ, 0 < C ∧ 0 ≤ D ∧ 0 < k ∧ 0 ≤ b ∧
      ∀ z, δ ≤ d i (π z) →
        k * Real.exp (-b * L z) * h z ≤ g z ∧
        g z ≤ C * Real.exp (D * L z) * h z) →
    ∃ N : ℕ, 0 < N ∧ ∀ z,
      Real.exp (-(N : ℝ) * L z) * h z ≤ g z ∧
      g z ≤ Real.exp ((N : ℝ) * L z) * h z

private theorem absorb_cost (L C D k b N : ℝ) (hl : 1 ≤ L)
    (hc : 0 < C) (hd : 0 ≤ D) (hk : 0 < k) (hb : 0 ≤ b)
    (hn : |Real.log C| + D + |Real.log k| + b ≤ N) :
    Real.exp (-N * L) ≤ k * Real.exp (-b * L) ∧
      C * Real.exp (D * L) ≤ Real.exp (N * L) := by
  have hl' : 0 ≤ L := zero_le_one.trans hl
  have h₁ := mul_le_mul_of_nonneg_right hn hl'
  have h₂ := le_mul_of_one_le_right (abs_nonneg (Real.log C)) hl
  have h₃ := le_mul_of_one_le_right (abs_nonneg (Real.log k)) hl
  constructor
  · rw [← Real.exp_log hk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [h₁, h₂, h₃, abs_nonneg (Real.log C), mul_nonneg hd hl',
      neg_le_abs (Real.log k)]
  · rw [← Real.exp_log hc, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [h₁, h₂, h₃, le_abs_self (Real.log C), abs_nonneg (Real.log k),
      mul_nonneg hb hl']

/-- Cover the compact ambient space by open sets on which
one projection works. Absorb all four costs of each selected
estimate before evaluating any regular test. -/
theorem native_disc_finite_cover : nativeDiscFiniteCoverContract := by
  classical
  intro X α Z _ _ d π L h g hd hx hl hh he
  choose i hi using hx
  let δ := fun x => min 1 (d (i x) x / 2)
  have hp (x) : δ x ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min zero_lt_one (half_pos (hi x)), min_le_left _ _⟩
  let U := fun x => {y | δ x < d (i x) y}
  have ho (x) : IsOpen (U x) := isOpen_lt continuous_const (hd _)
  have hu : univ ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x, lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hi x))⟩
  obtain ⟨J, hj⟩ := isCompact_univ.elim_finite_subcover U ho hu
  choose C D k b hC hD hk hb htest using fun x => he (i x) (δ x) (hp x)
  let R := fun x => |Real.log (C x)| + D x + |Real.log (k x)| + b x
  have hr (x) : 0 ≤ R x :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (hD x)) (abs_nonneg _)) (hb x)
  obtain ⟨N, hn⟩ := exists_nat_gt (∑ x ∈ J, R x)
  have hn' : 0 < (N : ℝ) := lt_of_le_of_lt (Finset.sum_nonneg fun x _ => hr x) hn
  refine ⟨N, by exact_mod_cast hn', ?_⟩
  intro z
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp (hj (mem_univ (π z)))
  have hN : R x ≤ (N : ℝ) :=
    (Finset.single_le_sum (f := R) (fun y _ => hr y) hx).trans hn.le
  obtain ⟨hlow, hupp⟩ := absorb_cost (L z) (C x) (D x) (k x) (b x) N (hl z)
    (hC x) (hD x) (hk x) (hb x) hN
  obtain ⟨h₁, h₂⟩ := htest x z (le_of_lt hz)
  exact ⟨(mul_le_mul_of_nonneg_right hlow (hh z)).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right hupp (hh z))⟩

end DifferentialGeometry.PDE.RicciFlow
end
