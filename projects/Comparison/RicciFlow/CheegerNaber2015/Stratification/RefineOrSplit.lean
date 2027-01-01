/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.StratumBallCover
import RicciFlow.CheegerNaber2015.Stratification.BasedSplittingAtScale

/-! The geometric alternative at one good scale in the CN13 covering argument. -/

noncomputable section

open Set
open scoped NNReal

universe u

namespace Metric

/-- At scale r, a rank-j chart on the larger ball either confines the good centers to a j-axis,
giving the sharp covering count, or improves to rank j+1 at the intermediate scale Ar.
The required tolerance depends only on the displayed data and the relative net bound. -/
theorem exists_cover_or_higher_chart_tolerance (j : ℕ) (N : ℝ → ℕ) (A : ℝ≥0)
    (hA : 1 ≤ A) {γ ψ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hψ : 0 < ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : Type u) [MetricSpace M] (p : M) (r : ℝ≥0),
      0 < r → (∀ s > 0, HasBallNet p (3 * (A * r : ℝ≥0)) (s * (A * r : ℝ≥0)) (N s)) →
      ∀ U ⊆ closedBall p r, HasBasedConeChart j δ (4 * (A * r)) p →
      (∀ q ∈ U, HasBasedConeChart 0 δ (4 * (A * r)) q) →
      HasCenteredBallCover U (γ * r) ((24 / γ) ^ j) ∨ HasBasedConeChart (j + 1) ψ (A * r) p := by
  have hApos : (0 : ℝ) < A := zero_lt_one.trans_le (show (1 : ℝ) ≤ A from hA)
  let τ := γ / (8 * A)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨ε, hε, _, H⟩ := exists_basedConeSplitting_tolerance_at_scale.{u,u,u} j N
    (by norm_num : (2 : ℝ) < 4) hτ hψ
  let δ := min (ε / 4) (γ / (32 * A))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : δ ≤ ε / 4 := min_le_left _ _
  have h₂ : δ * (32 * A) ≤ γ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _ : δ ≤ γ / (32 * A))
  refine ⟨δ, hδ, ?_⟩
  intro M mM p r hr hnet U hU hF hG
  let t := A * r
  have ht : 0 < t := mul_pos (show (0 : ℝ≥0) < A from hApos) hr
  have hrt : r ≤ t := le_mul_of_one_le_left (show (0 : ℝ≥0) ≤ r from zero_le) hA
  have herr : δ * (4 * (t : ℝ)) ≤ ε * t := by
    calc
      _ = (4 * δ) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) t.property
  have hmesh : δ * (4 * (t : ℝ)) ≤ γ * r / 8 := by
    change δ * (4 * ((A : ℝ) * r)) ≤ _
    calc
      _ = (δ * (32 * (A : ℝ))) * r / 8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ r.property) (by norm_num)
  have hτr : τ * t = γ * r / 8 := by
    change γ / (8 * (A : ℝ)) * ((A : ℝ) * r) = _
    field_simp
  obtain ⟨Z, mZ, cZ, F, hf⟩ := hF
  by_cases hc : ∀ y ∈ U, ∃ a, ∃ ha : SplitCone.axis a ∈
      closedBall (SplitCone.vertex : SplitCone j Z) (4 * (t : ℝ)),
      dist y (F ⟨SplitCone.axis a, ha⟩).val ≤ γ * r / 8
  · exact Or.inl (hasCenteredBallCover_of_axis_concentration (by positivity) hr hγ hγ₁ F hf
      hmesh hU hc)
  · push Not at hc
    obtain ⟨q, hq, hfar⟩ := hc
    obtain ⟨W, mW, cW, G, hg⟩ := hG q hq
    obtain ⟨g, hg'⟩ := hg.changeSource (SplitCone.zeroIsometry W)
      (rfl : SplitCone.zeroIsometry W SplitCone.vertex = EuclideanCone.vertex)
    refine Or.inr (H M p q t ht ((show dist q p ≤ r from hU hq).trans hrt) hnet
      Z W F g (hf.mono herr) (hg'.mono herr) ?_)
    intro a ha
    rw [hτr, dist_comm]
    exact (hfar a ha).le

end Metric
