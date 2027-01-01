/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.FiniteIndependence
import RicciFlow.CheegerJiangNaber.Entropy.Definitions

/-!
# Entropy-pinching infima with explicit admissible configurations

The observation radius remains explicit because Definition 4.23 omits its
domain, whereas Definition 4.4 uses `B₂r` and Proposition 6.4 uses `B_r`.
The empty admissible family has value infinity, not a spurious zero. No
existence of independent configurations or analytic entropy estimate is assumed.
-/

noncomputable section
open Metric Set
open scoped ENNReal

namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X]

/-- The finite sum of absolute entropy drops over the indicated time window. -/
def entropyTupleCost (W : ℝ → X → ℝ) (k : ℕ) (a b : ℝ)
    (u : Fin (k + 1) → X) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal |W b (u i) - W a (u i)|

/-- Pinching over configurations at separation scale `r` and observation radius
`R`, with the source's `r²` to `2r²` entropy window. -/
def independentEntropyPinching (W : ℝ → X → ℝ) (k : ℕ) (α r R : ℝ) (p : X) : ℝ≥0∞ :=
  ⨅ u : {u : Fin (k + 1) → X // IsIndependentTupleInBall k α r R p u},
    entropyTupleCost W k (r ^ 2) (2 * r ^ 2) u.val

omit [MetricSpace X] in
theorem entropyTupleCost_lt_top (W : ℝ → X → ℝ) (k : ℕ) (a b : ℝ)
    (u : Fin (k + 1) → X) : entropyTupleCost W k a b u < ⊤ := by
  unfold entropyTupleCost
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

/-- Any admissible tuple bounds the infimum from above. -/
theorem independentEntropyPinching_le (W : ℝ → X → ℝ) {k : ℕ} {α r R : ℝ} {p : X}
    {u : Fin (k + 1) → X} (hu : IsIndependentTupleInBall k α r R p u) :
    independentEntropyPinching W k α r R p ≤ entropyTupleCost W k (r ^ 2) (2 * r ^ 2) u := by
  unfold independentEntropyPinching
  exact iInf_le (fun w : {w : Fin (k + 1) → X // IsIndependentTupleInBall k α r R p w} =>
    entropyTupleCost W k (r ^ 2) (2 * r ^ 2) w.val) ⟨u, hu⟩

/-- A strict pinching bound supplies an actual admissible tuple with the same
strict cost bound; an empty family cannot satisfy the hypothesis. -/
theorem independentEntropyPinching_lt_iff (W : ℝ → X → ℝ) (k : ℕ) (α r R : ℝ)
    (p : X) (c : ℝ≥0∞) : independentEntropyPinching W k α r R p < c ↔
    ∃ u, IsIndependentTupleInBall k α r R p u ∧
      entropyTupleCost W k (r ^ 2) (2 * r ^ 2) u < c := by
  unfold independentEntropyPinching
  rw [iInf_lt_iff]
  exact ⟨fun ⟨u, h⟩ => ⟨u.val, u.property, h⟩,
    fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, h⟩⟩

/-- Finite pinching is equivalent to the existence of an admissible tuple. -/
theorem independentEntropyPinching_lt_top_iff (W : ℝ → X → ℝ) (k : ℕ)
    (α r R : ℝ) (p : X) : independentEntropyPinching W k α r R p < ⊤ ↔
    ∃ u, IsIndependentTupleInBall k α r R p u := by
  rw [independentEntropyPinching_lt_iff]
  exact ⟨fun ⟨u, hu, _⟩ => ⟨u, hu⟩,
    fun ⟨u, hu⟩ => ⟨u, hu, entropyTupleCost_lt_top W k _ _ u⟩⟩

/-- Enlarging the observation ball can only decrease the infimum. -/
theorem independentEntropyPinching_antitone_radius (W : ℝ → X → ℝ)
    (k : ℕ) (α r : ℝ) (p : X) {R S : ℝ} (hRS : R ≤ S) :
    independentEntropyPinching W k α r S p ≤ independentEntropyPinching W k α r R p := by
  apply le_iInf
  intro u
  exact independentEntropyPinching_le W (u.property.mono_ball hRS)

end CheegerJiangNaber
