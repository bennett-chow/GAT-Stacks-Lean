/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ThirdBounds
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Interior bounds through an arbitrary finite order

The target changes at each derivative. Keeping the estimates recursive
lets us reapply an argument for maps into any finite-dimensional space.
-/

open Set Filter
open scoped Topology ContDiff

namespace Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set E} {w : ℕ → E → F}

/-- Uniform bounds for values and for one actual derivative. -/
structure HasFirstBounds (K : Set E) (w : ℕ → E → F) : Prop where
  /-- Value bound on this compact patch. -/
  values : ∃ B, ∀ j, ∀ z ∈ K, ‖w j z‖ ≤ B
  /-- Differentiability in the ambient coordinates. -/
  diff : ∀ j, ∀ z ∈ K, DifferentiableAt ℝ (w j) z
  /-- Bound on the norm of the derivative. -/
  slopes : ∃ B, ∀ j, ∀ z ∈ K, ‖fderiv ℝ (w j) z‖ ≤ B

/-- The index counts how many times to pass to the derivative
after the first estimate. Index zero already includes one derivative. -/
def BoundsThrough (K : Set E) (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : ℕ → E → F) : Prop :=
  match n with
  | 0 => HasFirstBounds K w
  | k + 1 => HasFirstBounds K w ∧ BoundsThrough K k (fun j => fderiv ℝ (w j))

/-- The first bound can always be read off. -/
theorem BoundsThrough.first {n : ℕ} (h : BoundsThrough K n w) : HasFirstBounds K w := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

/-- Passing to a smaller patch and reindexing do not cost any
regularity or enlarge a bound. -/
theorem HasFirstBounds.reindex (h : HasFirstBounds K w) {S : Set E} (sub : S ⊆ K)
    (m : ℕ → ℕ) : HasFirstBounds S (fun j => w (m j)) := by
  obtain ⟨B, b⟩ := h.values
  obtain ⟨M, d⟩ := h.slopes
  exact ⟨⟨B, fun j z hz => b (m j) z (sub hz)⟩,
    fun j z hz => h.diff (m j) z (sub hz), ⟨M, fun j z hz => d (m j) z (sub hz)⟩⟩

/-- Reindex all derivatives together. -/
theorem BoundsThrough.reindex {n : ℕ} (h : BoundsThrough K n w) {S : Set E} (sub : S ⊆ K)
    (m : ℕ → ℕ) : BoundsThrough S n (fun j => w (m j)) := by
  induction n generalizing F with
  | zero => exact h.first.reindex sub m
  | succ n ih =>
    rw [BoundsThrough] at h ⊢
    exact ⟨h.1.reindex sub m, ih h.2⟩

/-- A common modulus of continuity on a convex patch. -/
theorem HasFirstBounds.equicontinuous (h : HasFirstBounds K w) (conv : Convex ℝ K) :
    Equicontinuous (fun j (z : K) => w j z) := by
  obtain ⟨B, b⟩ := h.slopes
  exact patch_equicontinuous conv h.diff b

/-- On a compact convex patch a subsequence converges uniformly
to a continuous map. This also works for derivative targets. -/
theorem HasFirstBounds.extract [FiniteDimensional ℝ F] (h : HasFirstBounds K w)
    (hk : IsCompact K) (conv : Convex ℝ K) :
    ∃ (m : ℕ → ℕ) (g : E → F), StrictMono m ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun j => w (m j)) g atTop K := by
  obtain ⟨B, b⟩ := h.values
  exact patch_subsequence hk (h.equicontinuous conv) (isCompact_closedBall 0 B)
    (fun j z hz => by simpa using b j z hz) id

end Real
