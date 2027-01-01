/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LiftedSteps

/-! # Restricting the smooth equations to the regular locus -/

open Filter Set Topology

namespace MeasureTheory

variable {X Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W] [MeasurableSpace W]
  {η : X → Y} {κ : X → W} {q : W → Y} {δ : ℕ → ℝ} {h : ℝ}
  {v : Y → ℝ} {U : ℕ → Y → ℝ} {old : ℕ → W → ℝ}
  {P : ℕ → Set (W → ℝ)} {m : ℕ → (W → ℝ) → Measure W} {ν : ℕ → Measure W}

/-- The old data are approximated on the entire model. The solutions
upstairs agree with U along the chosen lift. No value of U at a missing
point occurs in this condition. -/
def HasSmoothedEquations (η : X → Y) (κ : X → W) (q : W → Y) (δ : ℕ → ℝ)
    (v : Y → ℝ) (U : ℕ → Y → ℝ) (old : ℕ → W → ℝ) (h : ℝ)
    (P : ℕ → Set (W → ℝ)) (m : ℕ → (W → ℝ) → Measure W) (ν : ℕ → Measure W) : Prop :=
  ∀ j, Measurable (old j) ∧ (∀ y, |old j y - v (q y)| ≤ δ j) ∧
    ∃ (Q : Set (W → ℝ)) (u : W → ℝ), P j ⊆ Q ∧ IsLocalFixedMass Q (m j) ∧
      SolvesExponentialStep Q (m j) (ν j) h (old j) u ∧ U j ∘ η = u ∘ κ

/-- Compactness controls the old data on the exceptional fibers as
well. The two estimates and the equations use the identical sequence. -/
theorem HasSmoothedEquations.restrict [CompactSpace Y]
    (eq : HasSmoothedEquations η κ q δ v U old h P m ν) (cv : Continuous v)
    (over : ∀ x, q (κ x) = η x) (small : ∀ j, δ j ∈ Ioc 0 1)
    (lim : Tendsto δ atTop (𝓝 0)) :
    (∃ L, ∀ j x, |old j (κ x)| ≤ L) ∧
    (∀ x, Tendsto (fun j => old j (κ x)) atTop (𝓝 (v (η x)))) ∧
    HasLiftedSteps (fun j => U j ∘ η) h P m ν := by
  obtain ⟨M, hm⟩ := (isCompact_range cv.abs).bddAbove
  have bound (j) (y : W) : |old j y| ≤ 1 + M :=
    (sub_le_iff_le_add.mp (((abs_sub_abs_le_abs_sub (old j y) (v (q y))).trans
      ((eq j).2.1 y)).trans (small j).2)).trans (add_le_add le_rfl (hm (mem_range_self _)))
  refine ⟨⟨1 + M, fun j x => bound j _⟩, ?_, κ, 1 + M, ?_⟩
  · intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) lim
    rw [Real.norm_eq_abs, ← over x]
    exact (eq j).2.1 _
  intro j
  obtain ⟨meas, _, Q, u, sub, mass, sol, rest⟩ := eq j
  exact ⟨Q, old j, u, sub, mass, meas, bound j, sol, rest⟩

end MeasureTheory
