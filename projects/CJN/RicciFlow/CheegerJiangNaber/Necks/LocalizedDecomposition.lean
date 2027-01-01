/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.DecompositionContract

/-! A strengthened construction interface for the decomposition. The paper's
displayed existential contract remains unchanged. This data retains one family
of witnesses and the small radii needed for half-open quantitative scales.
Existence is open; the forgetful implications below are proved.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
universe u

namespace CheegerJiangNaber
variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Concrete witnesses for the seven conclusions, with radii bounded by one
quarter. This is a proposed stronger engine, not a claim that the bare displayed
contract already implies the bounds. No extra center localization is assumed. -/
structure LocalizedNeckDecompositionData (n k : ℕ) (v₀ : ℝ) (δ : ℝ≥0)
    (η C : ℝ) (p : X) (η₀ : ℝ → ℝ) (δ₁ : ℝ → ℝ → ℝ≥0) where
  neckIndex : Type u
  ballIndex : Type u
  countable_necks : Countable neckIndex
  countable_balls : Countable ballIndex
  neckCenter : neckIndex → X
  neckRadius : neckIndex → ℝ≥0
  neckSet : neckIndex → Set X
  zeroCenters : neckIndex → Set X
  ballCenter : ballIndex → X
  ballRadius : ballIndex → ℝ≥0
  singularSet : Set X
  nullSet : Set X
  neck : ∀ a, IsScaledNeckWithCenters n k v₀ δ η
    (neckCenter a) (neckRadius a) (neckSet a) (zeroCenters a)
  good_ball : ∀ b, 0 < ballRadius b ∧
    IsQuantitativelySymmetric (k + 1) (2 * η) (2 * ballRadius b) (ballCenter b)
  cover : ball p 1 ⊆
    (⋃ a, neckSet a ∩ ball (neckCenter a) (neckRadius a)) ∪
      (⋃ b, ball (ballCenter b) (ballRadius b)) ∪ singularSet
  singular_cover : singularSet ⊆
    (⋃ a, zeroCenters a ∩ ball (neckCenter a) (neckRadius a)) ∪ nullSet
  content : (∑' a, (neckRadius a : ℝ≥0∞) ^ k) +
    (∑' b, (ballRadius b : ℝ≥0∞) ^ k) + μH[(k : ℝ)] singularSet ≤ ENNReal.ofReal C
  null : μH[(k : ℝ)] nullSet = 0
  rectifiable : CountablyRectifiable k singularSet
  captures_strata : ∀ ε : ℝ, 0 < ε → η ≤ η₀ ε → δ ≤ δ₁ η ε →
    localQuantitativeStratum k ε 0 1 p ⊆ singularSet
  neck_radius_le : ∀ a, neckRadius a ≤ 1 / 4
  ball_radius_le : ∀ b, ballRadius b ≤ 1 / 4

attribute [instance] LocalizedNeckDecompositionData.countable_necks
  LocalizedNeckDecompositionData.countable_balls

variable {n k : ℕ} {v₀ η C : ℝ} {δ : ℝ≥0} {p : X}
  {η₀ : ℝ → ℝ} {δ₁ : ℝ → ℝ → ℝ≥0}

/-- Forgetting the radius bounds recovers the existing displayed contract with
exactly the same necks, balls, remainder and uniform thresholds. -/
theorem LocalizedNeckDecompositionData.hasNeckDecomposition
    (D : LocalizedNeckDecompositionData n k v₀ δ η C p η₀ δ₁) :
    HasNeckDecomposition n k v₀ δ η C p η₀ δ₁ :=
  ⟨D.neckIndex, D.ballIndex, D.countable_necks, D.countable_balls,
    D.neckCenter, D.neckRadius, D.neckSet, D.zeroCenters,
    D.ballCenter, D.ballRadius, D.singularSet, D.nullSet,
    D.neck, D.good_ball, D.cover, D.singular_cover, D.content,
    D.null, D.rectifiable, D.captures_strata⟩

/-- The actual doubled good-ball radius is a positive admissible test scale
strictly below one. This only addresses the center, not nearby points. -/
theorem LocalizedNeckDecompositionData.good_test_scale
    (D : LocalizedNeckDecompositionData n k v₀ δ η C p η₀ δ₁) (b : D.ballIndex) :
    0 < (2 * D.ballRadius b : ℝ≥0) ∧ (2 * D.ballRadius b : ℝ≥0) < 1 := by
  constructor
  · exact mul_pos (by norm_num) (D.good_ball b).1
  · have h := D.ball_radius_le b
    linarith

/-- The printed center exclusion is valid for the half-open stratum once the
actual symmetry scale has been kept below one. Exclusion throughout the good
ball still needs the separate geometric recentering lemma. -/
theorem LocalizedNeckDecompositionData.good_center_not_mem
    (D : LocalizedNeckDecompositionData n k v₀ δ η C p η₀ δ₁) (b : D.ballIndex)
    {ε : ℝ} (hε : 2 * η ≤ ε) {r : ℝ≥0} (hr : r ≤ 2 * D.ballRadius b) :
    D.ballCenter b ∉ quantitativeStratumLT k ε r 1 X := by
  intro hmem
  exact hmem _ hr (D.good_test_scale b).1 (D.good_test_scale b).2
    ((D.good_ball b).2.mono hε)

/-- The stronger open decomposition theorem, using the same uniform parameter
order as the original contract. The initial ξ² cover and all subsequent radius
decreases must establish the quarter-radius bounds. -/
def LocalizedNeckDecomposition (n : ℕ) (v : ℝ) : Prop :=
  ∃ v₀ : ℝ, 0 < v₀ ∧ ∃ (η₀ : ℝ → ℝ) (δ₀ : ℝ → ℝ≥0) (δ₁ : ℝ → ℝ → ℝ≥0),
    (∀ ε : ℝ, 0 < ε → 0 < η₀ ε) ∧
    (∀ η : ℝ, 0 < η → 0 < δ₀ η ∧ δ₀ η ≤ 1) ∧
    (∀ η ε : ℝ, 0 < η → 0 < ε → 0 < δ₁ η ε) ∧
    ∀ η : ℝ, 0 < η → ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ η →
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ n →
    ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
      IsNoncollapsedRicciLimit n v p →
        Nonempty (LocalizedNeckDecompositionData n k v₀ δ η C p η₀ δ₁)

/-- The strengthened engine implies the displayed theorem without changing
the parameter dependence or weakening any of its seven conclusions. -/
theorem LocalizedNeckDecomposition.neckDecomposition {n : ℕ} {v : ℝ}
    (h : LocalizedNeckDecomposition.{u} n v) : NeckDecomposition.{u} n v := by
  obtain ⟨v₀, hv₀, η₀, δ₀, δ₁, hη₀, hδ₀, hδ₁, hconstruct⟩ := h
  refine ⟨v₀, hv₀, η₀, δ₀, δ₁, hη₀, hδ₀, hδ₁, ?_⟩
  intro η hη δ hδ hδle
  obtain ⟨C, hC, hdata⟩ := hconstruct η hη δ hδ hδle
  refine ⟨C, hC, ?_⟩
  intro k hk Y mY pY sY bY q hY
  obtain ⟨D⟩ := hdata k hk Y mY pY sY bY q hY
  exact D.hasNeckDecomposition

end CheegerJiangNaber
