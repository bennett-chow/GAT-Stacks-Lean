/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StrictRestart

/-! # Iterating the interior approximation on a finite time grid -/

open Real Set
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

/-- One-step geometric data. The resolution estimates may depend
on both times and on the smooth old potential. -/
structure HasInteriorSteps (C : RegularMassChart X Y n)
    (B : X → Matrix (Fin n) (Fin n) ℂ) (b : ℝ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → I → LeviMean Y) (τ μ : Measure X) (R : X → ℝ)
    (P : ℝ → Set (X → ℝ)) (m : ℝ → (X → ℝ) → Measure X) : Prop where
  model : ∀ t ∈ Ioo 0 b, (C.atTime B t).HasStokesModel E (A t) τ (P t) (m t)
  frame : ∀ t ∈ Ioo 0 b, (C.atTime B t).HasVolumeFrame τ μ R
  approximate : ∀ r t : ℝ, 0 < r → r < t → t < b → ∀ f : Y → ℝ, Continuous f →
    (∀ y ∈ range C.inclusion, HasStrictMeans (A r) y f) →
    (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) →
    (C.atTime B t).HasInteriorApproximation (A t) τ μ (t - r) f

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] {N : ℕ} {t : ℕ → ℝ}

/-- Starting from a smooth strict input, construct the successive
solutions. Each solves both equations and qualifies as the next input. -/
theorem HasInteriorSteps.trajectory (data : C.HasInteriorSteps B b E A τ μ R P m)
    (inside : ∀ j ≤ N, t j ∈ Ioo 0 b) (inc : ∀ j < N, t j < t (j + 1))
    {w : X → ℝ} (start : w ∈ C.strictInputs (A (t 0))) :
    ∃ v : ℕ → X → ℝ, v 0 = w ∧ ∀ j < N,
      SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) μ (t (j + 1) - t j) (v j) (v (j + 1)) ∧
      v (j + 1) ∈ (C.atTime B (t (j + 1))).regularOutputs (A (t (j + 1))) ∧
      ∀ x, v (j + 1) x - v j x =
        (t (j + 1) - t j) * (C.atTime B (t (j + 1))).volumeSpeed R (v (j + 1)) x := by
  let S (j : ℕ) := {v : X → ℝ // j ≤ N → v ∈ C.strictInputs (A (t j))}
  have advance (j : ℕ) (v : S j) : ∃ u : S (j + 1), j < N →
      SolvesExponentialStep (P (t (j + 1))) (m (t (j + 1))) μ (t (j + 1) - t j) v.val u.val ∧
      u.val ∈ (C.atTime B (t (j + 1))).regularOutputs (A (t (j + 1))) ∧
      ∀ x, u.val x - v.val x =
        (t (j + 1) - t j) * (C.atTime B (t (j + 1))).volumeSpeed R u.val x := by
    by_cases hj : j < N
    · obtain ⟨sm, f, cf, rep, strict⟩ := v.property hj.le
      rw [rep] at sm
      have ht := inside (j + 1) hj
      have step := data.approximate _ _ (inside j hj.le).1 (inc j hj) ht.2 f cf strict sm
      obtain ⟨u, solve, reg, speed⟩ := step.regular_step (data.model _ ht) (data.frame _ ht)
        (sub_pos.mpr (inc j hj)) cf
      refine ⟨⟨u, fun _ => ⟨reg.1, reg.2.2⟩⟩, fun _ => ?_⟩
      rw [rep]
      exact ⟨solve, reg, speed⟩
    exact ⟨⟨0, fun h => (hj h).elim⟩, fun h => (hj h).elim⟩
  choose nextStep spec using advance
  let path : ∀ j, S j := Nat.rec ⟨w, fun _ => start⟩ nextStep
  exact ⟨fun j => (path j).val, rfl, fun j hj => spec j (path j) hj⟩

end MeasureTheory.RegularMassChart
