/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SmoothPatchLimit
import RicciFlow.Analysis.Elliptic.UniformPatchValues
import RicciFlow.Analysis.Elliptic.RegularJetPatch

/-! # A closed test patch inside a larger regular chart

We need smoothness at every point of the smaller patch. A bound on a
closed set alone need not identify the derivatives of the extension
at its boundary. The larger patch leaves room for differentiation.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {w : ℕ → E → ℝ}

/-- Recover the earlier numerical bounds through order three
with one common constant. -/
theorem BoundsThrough.third (h : BoundsThrough K 2 w) :
    ∃ B, ThirdBounds K w B := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  obtain ⟨V, v⟩ := h₀.values
  obtain ⟨A, a⟩ := h₀.slopes
  obtain ⟨B, b⟩ := h₁.slopes
  obtain ⟨C, c⟩ := h₂.slopes
  exact ⟨max (max V A) (max B C), h₀.diff, h₁.diff, h₂.diff,
    fun j x hx => (v j x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun j x hx => (a j x hx).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun j x hx => (b j x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun j x hx => (c j x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Real

open Real

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} [TopologicalSpace Y] {d : ℕ}
  {C : RegularMassChart X Y d} {x : X} {V : ℕ → Y → ℝ} {u : Y → ℝ}
  {K L : Set (Fin d → ℂ)}

/-- A smaller patch for tests and a larger one for estimates.
The bounds are independent of the approximation index. -/
structure HasInteriorEstimates (C : RegularMassChart X Y d) (x : X)
    (V : ℕ → Y → ℝ) (K L : Set (Fin d → ℂ)) : Prop where
  /-- Compact domain of tests. -/
  small : IsCompact K
  /-- Convex domain of tests. -/
  convex : Convex ℝ K
  /-- The test patch contains the origin in its interior. -/
  inside : (0 : Fin d → ℂ) ∈ interior K
  /-- The image of the smaller patch contains a neighborhood. -/
  covers : (C.inclusion ∘ C.chart x) '' K ∈ 𝓝 (C.inclusion x)
  /-- The smaller patch stays in the interior of the larger one. -/
  room : K ⊆ interior L
  /-- Compact domain for the estimates. -/
  large : IsCompact L
  /-- Convex domain for the estimates. -/
  segments : Convex ℝ L
  /-- A separate bound at every order, on this chart. -/
  estimates : ∀ n, BoundsThrough L n (fun j => C.chartValue x (V j))

/-- Pointwise convergence on the regular part now suffices for
all the data of a regular jet patch. The representative can be changed
outside the regular part. -/
theorem HasInteriorEstimates.patch (h : C.HasInteriorEstimates x V K L)
    (m : ℕ → ℕ) (lim : ∀ y ∈ range C.inclusion, Tendsto (fun j => V (m j) y) atTop (𝓝 (u y))) :
    C.IsJetPatch x (fun j => V (m j)) u K := by
  have sub : K ⊆ L := h.room.trans interior_subset
  have here : ∀ z, Tendsto (fun j => C.chartValue x (V (m j)) z) atTop
      (𝓝 (C.chartValue x u z)) := fun z => lim _ (mem_range_self (C.chart x z))
  have b := fun n => (h.estimates n).reindex (S := L) Subset.rfl m
  have small := (h.estimates 2).reindex sub m
  refine ⟨h.small, h.convex, h.inside, h.covers, ?_, ?_, small.third, ?_⟩
  · intro j
    have fixed := fun n => (b n).reindex (S := L) Subset.rfl (fun _ => j)
    exact (smooth_of_patch_limits (g := C.chartValue x (V (m j))) fixed h.large h.segments
      (fun _ _ => tendsto_const_nhds)).contDiffAt
        (isOpen_interior.mem_nhds (h.room (interior_subset h.inside)))
  · intro z hz
    exact (smooth_of_patch_limits b h.large h.segments (fun z _ => here z)).contDiffAt
      (isOpen_interior.mem_nhds (h.room hz))
  · exact patch_full_support (small.first.uniform h.small h.convex (fun z _ => here z))

end MeasureTheory.RegularMassChart
