/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.Manifold.RegularExhaustion
import DifferentialGeometry.Topology.Morse.Defs

/-!
# Exhaustions by compact regular sublevels

A regular sublevel exhaustion records smooth defining functions, regular levels,
compact domains, strict nesting, and coverage. Every sigma-compact smooth
boundaryless finite-dimensional manifold admits such an exhaustion, by the
pinned regular-superlevel construction applied to a compact exhaustion.
-/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.Morse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Compact regular sublevels nested in the strict next sublevel and exhausting the manifold. -/
structure RegularSublevelExhaustion where
  /-- Smooth functions defining the domains. -/
  function : ℕ → M → ℝ
  /-- The chosen regular levels. -/
  level : ℕ → ℝ
  /-- Each defining function is smooth. -/
  smooth : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (function n)
  /-- Each level is regular. -/
  regular : ∀ n (x : M), function n x = level n → ¬ IsCriticalPointAt I (function n) x
  /-- The closed sublevels are compact. -/
  compact : ∀ n, IsCompact (sublevel (function n) (level n))
  /-- Each domain lies in the next strict sublevel. -/
  nested : ∀ n, sublevel (function n) (level n) ⊆ {x | function (n + 1) x < level (n + 1)}
  /-- The strict sublevels cover the manifold. -/
  exhaustive : ∀ x : M, ∃ n, function n x < level n

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A sigma-compact smooth boundaryless manifold has a regular sublevel exhaustion. -/
theorem nonempty_regularSublevelExhaustion :
    Nonempty (RegularSublevelExhaustion (M := M) I) := by
  let : LocallyCompactSpace M := _root_.Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨D, f, r, h⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_regular_superlevel_compact_exhaustion
      (I := I) (CompactExhaustion.choice M)
  have hset (n : ℕ) : sublevel (-f n) (-r n) = D n := by
    rw [(h n).1]
    ext x
    change -f n x ≤ -r n ↔ r n ≤ f n x
    exact neg_le_neg_iff
  refine ⟨{ function := fun n => -f n
            level := fun n => -r n
            smooth := fun n => (h n).2.2.2.1.neg
            regular := ?_
            compact := fun n => (hset n).symm ▸ D.isCompact n
            nested := ?_
            exhaustive := ?_ }⟩
  · intro n x hx hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hreg⟩ := h n
    have hfx : f n x = r n := by simpa only [Pi.neg_apply, neg_inj] using hx
    apply hreg x hfx
    have hc' : mfderiv I 𝓘(ℝ, ℝ) (-f n) x = 0 := hc
    rw [mfderiv_neg] at hc'
    exact neg_eq_zero.mp hc'
  · intro n x hx
    have hxD : x ∈ D n := by simpa only [hset n] using hx
    have hxint := D.subset_interior_succ n hxD
    have hint := (h (n + 1)).2.2.2.2.2.2.2.2.2.1
    rw [hint] at hxint
    simpa only [mem_ofPred_eq, Pi.neg_apply, neg_lt_neg_iff] using hxint
  · intro x
    obtain ⟨n, hn⟩ := D.exists_mem x
    have hxint := D.subset_interior_succ n hn
    have hint := (h (n + 1)).2.2.2.2.2.2.2.2.2.1
    rw [hint] at hxint
    exact ⟨n + 1, by simpa only [mem_ofPred_eq, Pi.neg_apply, neg_lt_neg_iff] using hxint⟩
end DifferentialGeometry.Topology.Morse
