/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.RefineOrSplit

/-! Iteration of the two-center alternative down a finite geometric ladder of observation radii. -/

noncomputable section

open Set
open scoped NNReal

universe u

namespace Metric

/-- Starting from j axes with m further ranks allowed, a single uniform input tolerance
suffices for all the successive concentration tests. The last comparison uses the original
center and the original radius r. -/
theorem exists_iterated_axis_cover_tolerance (m j : ℕ) (N : ℝ → ℕ) {γ η : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : Type u) [MetricSpace M] (p : M) (r : ℝ≥0),
      0 < r → (∀ i ≤ m, ∀ s > 0, HasBallNet p (3 * ((4 ^ i * r : ℝ≥0) : ℝ))
        (s * ((4 ^ i * r : ℝ≥0) : ℝ)) (N s)) →
      ∀ U ⊆ closedBall p r, HasBasedConeChart j δ (4 ^ (m + 1) * r) p →
      (∀ i ≤ m, ∀ q ∈ U, HasBasedConeChart 0 δ (4 ^ (i + 1) * r) q) →
      ¬ HasBasedConeChart (j + m + 1) η r p →
      HasCenteredBallCover U (γ * r) ((24 / γ) ^ (j + m)) := by
  induction m generalizing j with
  | zero =>
    obtain ⟨δ, hδ, H⟩ := exists_cover_or_higher_chart_tolerance.{u} j N 1 le_rfl hγ hγ₁ hη
    refine ⟨δ, hδ, ?_⟩
    intro M mM p r hr hnet U hU hF hG hbad
    obtain h | h := H M p r hr (by simpa using hnet 0 le_rfl) U hU (by simpa using hF)
      (by simpa using hG 0 le_rfl)
    · simpa using h
    · exact (hbad (by simpa using h)).elim
  | succ m ih =>
    obtain ⟨ν, hν, Hν⟩ := ih (j + 1)
    let A : ℝ≥0 := 4 ^ (m + 1)
    have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
    obtain ⟨ε, hε, Hε⟩ := exists_cover_or_higher_chart_tolerance.{u} j N A hA hγ hγ₁ hν
    let δ := min ε ν
    have hdε : δ ≤ ε := min_le_left _ _
    have hdν : δ ≤ ν := min_le_right _ _
    refine ⟨δ, lt_min hε hν, ?_⟩
    intro M mM p r hr hnet U hU hF hG hbad
    have hscale : 4 ^ (m + 1 + 1) * r = 4 * (A * r) := by rw [pow_succ', mul_assoc]
    obtain h | h := Hε M p r hr (hnet (m + 1) le_rfl) U hU
      (hscale ▸ hF.mono hdε) (fun q hq => hscale ▸ (hG (m + 1) le_rfl q hq).mono hdε)
    · apply h.mono_bound
      exact pow_le_pow_right₀ ((one_le_div hγ).mpr (by linarith)) (by omega)
    · have hh := Hν M p r hr (fun i hi => hnet i (by omega)) U hU h
        (fun i hi q hq => (hG i (by omega) q hq).mono hdν) (by
          intro H
          exact hbad (by convert H using 1; omega))
      convert hh using 1; congr 1; omega

end Metric
