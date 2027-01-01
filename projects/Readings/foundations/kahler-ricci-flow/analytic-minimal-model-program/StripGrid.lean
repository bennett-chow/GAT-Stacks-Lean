/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripIteration
import RicciFlow.Analysis.Elliptic.ImplicitGrid

/-! # Retaining the exact scalar equations in a strip iteration -/

open Set Function

namespace MeasureTheory

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
  {U : I → Set E} {R L : ℝ} {J : E →L[ℝ] E} {b : ℕ → I → E → E → ℝ}
  {ι : I → E → X} {ψ : X → ℝ → ℝ} {a : X → Y} {N n : ℕ}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {σ : Measure X}
  {T : ℝ} {t : ℕ → ℝ}

/-- Use all three conclusions of the strip step. This keeps the
prescribed time, operator and volume visible at each parameter,
including on the continuation outside the interval. -/
theorem IsStripFamily.implicit_grid (start : IsStripFamily μ U R L J (b 0) ι a ψ)
    (zero : t 0 = 0) (last : t N ≤ T) (inc : ∀ j < N, t j < t (j + 1))
    (advance : ∀ j < N, ∀ v, IsStripFamily μ U R L J (b j) ι a v →
      ∃ u, HasProfileStep Y n R v u ∧ IsStripFamily μ U R L J (b (j + 1)) ι a u ∧
        ∀ r, SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) σ (t (j + 1) - t j)
          (fun x => v x r) (fun x => u x r)) :
    ∃ V : ℕ → X → ℝ → ℝ, (∀ j ≤ N, IsStripFamily μ U R L J (b j) ι a (V j)) ∧
      (∀ j ≤ N, IsProfileMesh Y n R ψ (V j)) ∧
      ∀ r, IsImplicitGrid σ (fun x => ψ x r) T P m N t (fun j x => V j x r) := by
  let S (j : ℕ) := {v // j ≤ N → IsStripFamily μ U R L J (b j) ι a v}
  have nextStep (j : ℕ) (v : S j) :
      ∃ u : S (j + 1), j < N → HasProfileStep Y n R v.val u.val ∧
        ∀ r, SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) σ (t (j + 1) - t j)
          (fun x => v.val x r) (fun x => u.val x r) := by
    by_cases hj : j < N
    · obtain ⟨u, step, family, sol⟩ := advance j hj _ (v.property hj.le)
      exact ⟨⟨u, fun _ => family⟩, fun _ => ⟨step, sol⟩⟩
    exact ⟨⟨0, fun h => (hj h).elim⟩, fun h => (hj h).elim⟩
  choose nextNode spec using nextStep
  let V : ∀ j, S j := Nat.rec ⟨ψ, fun _ => start⟩ nextNode
  refine ⟨fun j => (V j).val, fun j => (V j).property, ?_, ?_⟩
  · intro j hj
    exact ⟨fun k => (V k).val, j, rfl, rfl, fun k hk => (spec k (V k) (hk.trans_le hj)).1⟩
  intro r
  exact ⟨zero, last, rfl, inc, fun j hj => (spec j (V j) hj).2 r⟩

end MeasureTheory
