/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.GeometricContinuityCover
import CheegerColdingNaber.MeasureTheory.PowerBallCollar
import Mathlib.Analysis.SpecificLimits.Basic

/-! Quantitative continuity covers from actual power-volume comparison. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- Sharp power comparison constructs arbitrarily accurate finite separated
continuity covers. The number of layers and enlargement parameter are chosen
before both the covered set and the initial radius; their positive relative-radius
bound therefore does
not deteriorate when that radius is later reduced for sampling admissibility. -/
theorem MeasureTheory.exists_uniform_power_cover_parameters
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (d : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (A : Set X), TotallyBounded A → MeasurableSet A → ∀ S : ℝ,
      (∀ z ∈ A, ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
        μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ d) * μ (closedBall z a)) →
      ∀ r₀ : ℝ≥0, 0 < r₀ → 4 * (r₀ : ℝ) < S →
      ∃ P : ℕ → Set X, (∀ n, P n ⊆ A ∧ (P n).Finite) ∧
        ∃ s : (Σ n : Fin N, P n) → ℝ,
          (∀ j, ((δ / 4) ^ N * r₀ : ℝ≥0) / 2 < s j ∧
            0 < s j ∧ s j < (r₀ * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) ∧
            (r₀ * (δ / 4) ^ (j.1 : ℕ) : ℝ≥0) ≤ r₀ ∧
            μ (sphere j.2.val (s j)) = 0) ∧
          (∀ j k, j ≠ k → ∀ x ∈ closedBall j.2.val (s j),
            ∀ y ∈ closedBall k.2.val (s k), min (s j) (s k) ≤ dist x y) ∧
          μ (A \ ⋃ j, ball j.2.val (s j)) < ENNReal.ofReal ε := by
  let M := μ.real univ
  have hNlim : Tendsto (fun N : ℕ => (4 : ℝ) ^ d / (N : ℝ) * M) atTop (𝓝 0) := by
    simpa only [div_mul_eq_mul_div] using
      (tendsto_const_div_atTop_nhds_zero_nat ((4 : ℝ) ^ d * M))
  obtain ⟨N, hNm, hN⟩ :=
    ((hNlim.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 4)))).and
      (eventually_gt_atTop (0 : ℕ))).exists
  have hδlim : Tendsto (fun δ : ℝ => ((1 + δ) ^ d - 1) * M)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => ((1 + δ) ^ d - 1) * M) := by fun_prop
    have hh := (hc.continuousAt (x := 0)).tendsto
    simpa only [add_zero, one_pow, sub_self, zero_mul] using
      (hh.mono_left nhdsWithin_le_nhds :
        Tendsto (fun δ : ℝ => ((1 + δ) ^ d - 1) * M) (𝓝[>] (0 : ℝ)) _)
  obtain ⟨δ', hδm, hδI⟩ :=
    ((hδlim.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 4)))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  let δ : ℝ≥0 := ⟨δ', hδI.1.le⟩
  have hδ : 0 < δ := by exact_mod_cast hδI.1
  have hδone : δ ≤ 1 := by exact_mod_cast hδI.2.le
  refine ⟨N, hN, δ, hδ, hδone, ?_⟩
  intro A hA hAm S hcomp r₀ hr₀ hS
  have hr (n : ℕ) : (0 : ℝ) < (r₀ * (δ / 4) ^ n : ℝ≥0) := by
    exact_mod_cast mul_pos hr₀ (pow_pos (div_pos hδ (by norm_num)) n)
  have hmax (n : ℕ) : (r₀ * (δ / 4) ^ n : ℝ≥0) ≤ r₀ := by
    have hq : δ / 4 ≤ (1 : ℝ≥0) := by linarith
    exact mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by positivity) hq)
  have hmaxreal (n : ℕ) : ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ) ≤ r₀ := by
    exact_mod_cast hmax n
  have hω : 0 ≤ (1 + (δ : ℝ)) ^ d - 1 := by
    have hh := one_le_pow₀ (show (1 : ℝ) ≤ 1 + δ by linarith [δ.coe_nonneg]) (n := d)
    linarith
  apply hA.exists_geometric_continuity_cover hAm μ hr₀ hδ hδone
    (C := (4 : ℝ) ^ d) (ω := (1 + (δ : ℝ)) ^ d - 1) (by positivity) hω
  · intro n z hz
    have hh := ball_power_ratio_real μ z d (hcomp z hz) (hr n)
      (show ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ) ≤
        4 * ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ) by linarith [hr n])
      (show 4 * ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ) < S by linarith [hmaxreal n])
    have heq : (4 * ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ)) /
        ((r₀ * (δ / 4) ^ n : ℝ≥0) : ℝ) = 4 := by field_simp
    rwa [heq] at hh
  · intro n z hz
    apply ball_collar_real_le_of_power_ratio μ z d (hcomp z hz) (hr n) δ.coe_nonneg
    have hδreal : (δ : ℝ) ≤ 1 := by exact_mod_cast hδone
    nlinarith [hr n, hmaxreal n]
  · exact hN
  · change ((4 : ℝ) ^ d / (N : ℝ) + ((1 + δ') ^ d - 1)) * M < ε
    nlinarith
