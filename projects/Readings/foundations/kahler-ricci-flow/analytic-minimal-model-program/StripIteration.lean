/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripAdvance

/-! # Constructing the mesh from the individual steps

The backgrounds are indexed by discrete time. The hypotheses for
one step are used only up to the prescribed end of the grid.
-/

open Set Function

namespace MeasureTheory

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
  {U : I → Set E} {R L : ℝ} {J : E →L[ℝ] E} {b : ℕ → I → E → E → ℝ}
  {ι : I → E → X} {ψ : X → ℝ → ℝ} {a : X → Y} {N n : ℕ}

/-- Iterate any collection of admissible one-step constructions,
retaining the final strip family and the whole trajectory. -/
theorem IsStripFamily.iterate (start : IsStripFamily μ U R L J (b 0) ι a ψ)
    (advance : ∀ j < N, ∀ v, IsStripFamily μ U R L J (b j) ι a v →
      ∃ u, HasProfileStep Y n R v u ∧ IsStripFamily μ U R L J (b (j + 1)) ι a u) :
    ∃ V : ℕ → X → ℝ → ℝ, V 0 = ψ ∧ (∀ j < N, HasProfileStep Y n R (V j) (V (j + 1))) ∧
      IsStripFamily μ U R L J (b N) ι a (V N) := by
  induction N with
  | zero => exact ⟨fun _ => ψ, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, start⟩
  | succ k ih =>
    obtain ⟨V, init, steps, last⟩ := ih fun j hj => advance j (Nat.lt_succ_of_lt hj)
    obtain ⟨w, step, family⟩ := advance k (Nat.lt_succ_self _) _ last
    refine ⟨update V (k + 1) w, by simpa using init, ?_, by simpa using family⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · rw [update_of_ne (ne_of_lt hj), update_of_ne (ne_of_lt (Nat.succ_lt_succ h))]
      exact steps j h
    rw [update_of_ne (ne_of_lt hj), update_self]
    exact step

/-- In a covering family of open charts, extract the three
properties used at the last node by the metric theorem. -/
theorem IsStripFamily.last_node (start : IsStripFamily μ U R L J (b 0) ι a ψ)
    (advance : ∀ j < N, ∀ v, IsStripFamily μ U R L J (b j) ι a v →
      ∃ u, HasProfileStep Y n R v u ∧ IsStripFamily μ U R L J (b (j + 1)) ι a u)
    (ca : Continuous a) (ho : ∀ i, IsOpen (U i))
    (covers : ∀ x, ∃ i z, z ∈ U i ∧ ι i z = x ∧ b N i z 0 = 0) :
    ∃ u, IsProfileMesh Y n R ψ u ∧ Continuous (uncurry u) ∧ HasVerticalCharts μ R u := by
  obtain ⟨V, init, steps, last⟩ := start.iterate advance
  exact ⟨V N, ⟨V, N, init, rfl, steps⟩, last.continuous ca, last.vertical ho covers⟩

end MeasureTheory
