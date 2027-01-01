/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Choosing the charged radius among dyadic annuli

In the bad-center covering step of Bamler III, Proposition 17.3, the charge
of one stopping pole is split over dyadic transport balls `R_j = 2^j L₀ ρ`.
If the weighted sum of their masses is at least a fixed amount, then one
ball carries at least its prescribed share. This is the radius choice made
before Vitali.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace RicciFlow.Bamler.Structure

/-- Pigeonhole for weighted masses: if `∑ b_j m_j ≥ c` and `∑ b_j w_j ≤ 1`
with nonnegative weights, some index has `m_j ≥ c w_j`. -/
theorem exists_index_mass_ge_of_weighted_sum
    {N : ℕ} (b w m : ℕ → ℝ) {c : ℝ}
    (hb : ∀ j ∈ range N, 0 ≤ b j) (hw : ∑ j ∈ range N, b j * w j ≤ 1)
    (hc : 0 < c) (hsum : c ≤ ∑ j ∈ range N, b j * m j) :
    ∃ j ∈ range N, c * w j ≤ m j := by
  by_contra hcon
  push Not at hcon
  have heq : ∑ j ∈ range N, b j * (c * w j) = c * ∑ j ∈ range N, b j * w j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hpos : 0 < ∑ j ∈ range N, b j * m j := hc.trans_le hsum
  -- strictness: some term has b_j > 0 and m_j < c w_j
  have hne : ∃ j ∈ range N, 0 < b j * m j := by
    by_contra h
    push Not at h
    have := sum_nonpos h
    linarith only [this, hpos]
  obtain ⟨j₀, hj₀, hbm⟩ := hne
  have hstrict : ∑ j ∈ range N, b j * m j < ∑ j ∈ range N, b j * (c * w j) := by
    apply sum_lt_sum fun j hj => mul_le_mul_of_nonneg_left (hcon j hj).le (hb j hj)
    refine ⟨j₀, hj₀, ?_⟩
    have hb0 : 0 < b j₀ := by
      rcases (hb j₀ hj₀).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hbm; exact absurd hbm (lt_irrefl 0)
    exact mul_lt_mul_of_pos_left (hcon j₀ hj₀) hb0
  have h1 : c * ∑ j ∈ range N, b j * w j ≤ c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hc.le
  linarith only [hsum, hstrict, heq, h1]


/-- Pigeonhole with an exterior tail: if the total charge is split into
annulus masses plus a small multiple of the full mass, one annulus carries
at least half of its prescribed share. -/
theorem exists_index_mass_ge_of_weighted_sum_add_tail
    {N : ℕ} (b w m : ℕ → ℝ) {c₀ C τ U : ℝ}
    (hb : ∀ j ∈ range N, 0 ≤ b j) (hw : ∑ j ∈ range N, b j * w j ≤ 1)
    (hc₀ : 0 < c₀) (hC : 0 < C)
    (hint : c₀ ≤ C * (∑ j ∈ range N, b j * m j + τ * U))
    (htail : C * (τ * U) ≤ c₀ / 2) :
    ∃ j ∈ range N, c₀ / (2 * C) * w j ≤ m j := by
  apply exists_index_mass_ge_of_weighted_sum b w m hb hw (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hint, htail, hC]

/-- Lintegral form of the annulus domination: a pointwise bound of the
charged density by a weighted sum of indicators of the balls plus a constant
tail controls the charged integral by the ball masses of the density
measure. -/
theorem lintegral_le_weighted_ball_masses
    {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) {N : ℕ}
    (h ρd : Ω → ℝ≥0∞) (hρd : Measurable ρd) (P : ℕ → Set Ω)
    (hP : ∀ j, MeasurableSet (P j)) (b : ℕ → ℝ≥0∞) (τ C : ℝ≥0∞)
    (hdom : ∀ z, h z ≤ C * ((∑ j ∈ range N, b j * (P j).indicator 1 z + τ) * ρd z)) :
    ∫⁻ z, h z ∂lam ≤ C * (∑ j ∈ range N, b j * (lam.withDensity ρd) (P j) +
      τ * (lam.withDensity ρd) Set.univ) := by
  have hind (j : ℕ) (z : Ω) : (P j).indicator 1 z * ρd z = (P j).indicator ρd z := by
    by_cases hz : z ∈ P j <;> simp [hz]
  have hpt (z : Ω) : (∑ j ∈ range N, b j * (P j).indicator 1 z + τ) * ρd z =
      ∑ j ∈ range N, b j * (P j).indicator ρd z + τ * ρd z := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, hind]
  have hmeas : Measurable fun z => ∑ j ∈ range N, b j * (P j).indicator ρd z + τ * ρd z :=
    (Finset.measurable_sum _ fun j _ => (hρd.indicator (hP j)).const_mul _).add
      (hρd.const_mul _)
  calc ∫⁻ z, h z ∂lam
      ≤ ∫⁻ z, C * ((∑ j ∈ range N, b j * (P j).indicator 1 z + τ) * ρd z) ∂lam :=
        lintegral_mono hdom
    _ = C * ∫⁻ z, (∑ j ∈ range N, b j * (P j).indicator ρd z + τ * ρd z) ∂lam := by
        simp_rw [hpt]
        exact lintegral_const_mul C hmeas
    _ = _ := by
        rw [lintegral_add_right _ (hρd.const_mul _),
          lintegral_finsetSum _ fun j _ => (hρd.indicator (hP j)).const_mul _,
          lintegral_const_mul _ hρd, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_const_mul _ (hρd.indicator (hP j)), lintegral_indicator (hP j),
          withDensity_apply _ (hP j)]

end RicciFlow.Bamler.Structure
