/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.DecompositionContract
import RicciFlow.CheegerJiangNaber.Strata.Measurability

/-! The measure and rectifiability consequences of an actual neck decomposition.
These are conditional reductions: the geometric decomposition is still open.
The every-tangent assertion and sharp tube bound are not conclusions of this
module and cannot be inferred merely from the existence of measurable charts.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
universe u

namespace CheegerJiangNaber
variable {n k : ℕ} {v₀ η C ε : ℝ} {δ : ℝ≥0}
  {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : X} {η₀ : ℝ → ℝ} {δ₁ : ℝ → ℝ → ℝ≥0}

theorem HasNeckDecomposition.quantitative_measure_rectifiable
    (h : HasNeckDecomposition n k v₀ δ η C p η₀ δ₁)
    (hε : 0 < ε) (hη : η ≤ η₀ ε) (hδ : δ ≤ δ₁ η ε)
    (hmeas : NullMeasurableSet (localQuantitativeStratum k ε 0 1 p) μH[(k : ℝ)]) :
    μH[(k : ℝ)] (localQuantitativeStratum k ε 0 1 p) ≤ ENNReal.ofReal C ∧
      CountablyRectifiable k (localQuantitativeStratum k ε 0 1 p) := by
  obtain ⟨A, B, _, _, xₐ, rₐ, Nₐ, C₀ₐ, xᵦ, rᵦ, S, T,
    _, _, _, _, hcontent, _, hrect, hcapture⟩ := h
  have hsub := hcapture ε hε hη hδ
  refine ⟨?_, hrect.mono hsub hmeas⟩
  exact (measure_mono hsub).trans ((show μH[(k : ℝ)] S ≤
    (∑' a, (rₐ a : ℝ≥0∞) ^ k) + (∑' b, (rᵦ b : ℝ≥0∞) ^ k) + μH[(k : ℝ)] S
    from le_add_self).trans hcontent)

/-- Theorem 2.12 implies the finite-measure and rectifiability portions of
Theorem 1.9. The choice of η, δ and C is made before the space, preserving the
printed uniform dependence. This does not prove the assumed decomposition. -/
theorem NeckDecomposition.quantitative_measure_rectifiable {n : ℕ} {v : ℝ}
    (h : NeckDecomposition.{u} n v) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ n →
      ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
        (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
        IsNoncollapsedRicciLimit n v p →
        μH[(k : ℝ)] (localQuantitativeStratum k ε 0 1 p) ≤ ENNReal.ofReal C ∧
          CountablyRectifiable k (localQuantitativeStratum k ε 0 1 p) := by
  obtain ⟨v₀, _, η₀, δ₀, δ₁, hη₀, hδ₀, hδ₁, hdecomp⟩ := h
  let η := η₀ ε / 2
  have hη : 0 < η := half_pos (hη₀ ε hε)
  have hηle : η ≤ η₀ ε := half_le_self (hη₀ ε hε).le
  let δ := min (δ₀ η) (δ₁ η ε)
  have hδ : 0 < δ := lt_min (hδ₀ η hη).1 (hδ₁ η ε hη hε)
  obtain ⟨C, hC, hcover⟩ := hdecomp η hη δ hδ (min_le_left _ _)
  refine ⟨C, hC, ?_⟩
  intro k hk X mX pX sX bX p hX
  exact (hcover k hk X mX pX sX bX p hX).quantitative_measure_rectifiable hε hηle
    (min_le_right _ _) (hX.measurableSet_localQuantitativeStratum hn k ε 0 1).nullMeasurableSet

end CheegerJiangNaber
