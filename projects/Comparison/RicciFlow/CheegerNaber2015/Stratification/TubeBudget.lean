/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.TubeOfCover
import RicciFlow.CheegerNaber2015.Stratification.CoverExponents

/-! Full quantitative-stratum tube bounds from a finite exceptional-scale budget. -/

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

universe u

namespace Metric

/-- Uniform measure-theoretic endpoint of the CN13 decomposition. The radius and cone
tolerance are chosen before the geometry. The only good-scale hypothesis is a uniform bound
on the number of failures at each stratum point. -/
theorem exists_tube_bound_of_cone_scale_budget (n k : ℕ) (N : ℝ → ℕ) {η ψ : ℝ}
    (hη : 0 < η) (hψ : 0 < ψ) :
    ∃ (γ : ℝ≥0) (ε : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < ε ∧
      ∀ (a : ℝ≥0), 0 < a → 4 ^ k * a ≤ 1 → ∀ (K : ℕ) (B V : ℝ), 0 ≤ B → 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [MetricSpace M] [ProperSpace M] [MeasurableSpace M]
      (μ : Measure M) (p : M),
      (∀ x ∈ closedBall p 1, ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ s > 0,
        HasBallNet x (3 * t) (s * t) (N s)) →
      (∀ x ∈ ball p 1, ∀ t : ℝ≥0, 0 < t → t ≤ a →
        μ (ball x (2 * t)) ≤ ENNReal.ofReal (B * (t : ℝ) ^ n)) →
      μ (thickening 1 (ball p 1)) ≤ ENNReal.ofReal V →
      (∀ J : ℕ, ∀ x ∈ quantitativeStratum k ψ (geometricRadius a γ J) M ∩ ball p 1,
        (exceptionalScales
          (fun y i => HasBasedConeChart 0 ε ((2 * 4 ^ (k + 1)) * geometricRadius a γ i) y)
          J x).card ≤ K) →
      HasQuantitativeStratumTubeBound μ (ball p 1) n k ψ η C := by
  obtain ⟨γ, hγ, hγ₁, hcost⟩ := exists_stratum_refinement_ratio k hη
  obtain ⟨ε, hε, H⟩ := exists_stratum_pattern_cover_tolerance.{u} k N hγ hγ₁.le hψ
  refine ⟨γ, ε, hγ, hγ₁, hε, ?_⟩
  intro a ha hscale K B V hB hV
  let α := (n : ℝ) - k - η
  obtain ⟨D, hD, HD⟩ := exists_geometric_cover_cost_bound k K
    (show (0 : ℝ) < γ from hγ) (show (0 : ℝ) < a from ha)
    (show 0 ≤ max 1 (N ((γ : ℝ) / 2) : ℝ) from zero_le_one.trans (le_max_left _ _))
    (Nat.cast_nonneg (N ((a : ℝ) / 2))) hcost
  let C := max (D * B * ((γ : ℝ)⁻¹ ^ α)) (V * ((a : ℝ)⁻¹ ^ α))
  refine ⟨max 1 (max V C), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro M mM pm bm μ p hn hv hlarge hbudget
  by_cases hα : 0 ≤ α
  · have hsmall (i : ℕ) : let r := geometricRadius a γ i
        μ (thickening r (quantitativeStratum k ψ r M ∩ ball p 1)) ≤
        ENNReal.ofReal (D * B) * ENNReal.ofReal ((r : ℝ) ^ α) := by
      let r := geometricRadius a γ i
      have hr : (0 : ℝ≥0) < r := mul_pos (pow_pos hγ _) ha
      have hra : r ≤ a := by simpa [r, geometricRadius] using
        (geometricRadius_antitone a hγ₁.le (Nat.zero_le i))
      have HH := H M p a ha hscale hn i K (hbudget i)
      have hR : (r : ℝ) = (γ : ℝ) ^ i * a := by simp [r, geometricRadius]
      have hcov := HH.mono_bound (by simpa only [← hR] using HD i)
      exact hcov.volume_tube hr hB μ (fun x hx => hv x hx.2 r hr hra)
    have hh := hasQuantitativeStratumTubeBound_of_geometric_bounds μ (ball p 1) ha hγ hγ₁
      hV (mul_nonneg hD.le hB) hα hlarge hsmall
    intro r hr hr₁
    exact (hh r hr hr₁).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (show C ≤ max 1 (max V C)
      from (le_max_right V C).trans (le_max_right _ _))) _)
  · intro r hr hr₁
    have hsub := (thickening_subset_of_subset (r : ℝ) (inter_subset_right (s :=
      quantitativeStratum k ψ r M) (t := ball p 1))).trans
      (thickening_mono (show (r : ℝ) ≤ 1 from hr₁) _)
    have hpow : 1 ≤ (r : ℝ) ^ α :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁ (le_of_not_ge hα)
    apply ((measure_mono hsub).trans hlarge).trans
    calc
      _ ≤ ENNReal.ofReal (max 1 (max V C)) := ENNReal.ofReal_le_ofReal
        ((le_max_left V C).trans (le_max_right _ _))
      _ ≤ _ := le_mul_of_one_le_right zero_le (by simpa using ENNReal.ofReal_le_ofReal hpow)

end Metric
