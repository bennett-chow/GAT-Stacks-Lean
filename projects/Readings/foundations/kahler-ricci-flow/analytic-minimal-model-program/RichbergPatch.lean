/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MaximumGerm

/-! # One replacement with an open core and a closed support

The replacement is a smooth maximum on an open patch. Outside a
closed set strictly inside that patch it agrees with the old function.
Hence no differentiability at the boundary of a patch is needed.
-/

open Filter Set
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y]

/-- For the indicated open core and closed support, a local candidate
sits above the old function on the core and below it off the support. -/
structure IsRichbergPatch (P S : Y → (Y → ℝ) → Prop)
    (u v : Y → ℝ) (core K O : Set Y) (δ ε : ℝ) : Prop where
  open_core : IsOpen core
  core_sub : core ⊆ O
  closed : IsClosed K
  sub : K ⊆ O
  interior : IsOpen O
  width : 0 < δ
  small : δ ≤ ε / 2
  cont : ContinuousOn v O
  strict : ∀ y ∈ O, P y v
  smooth : ∀ y ∈ O, S y v
  upper : ∀ y ∈ O, v y ≤ u y + ε / 2
  above : ∀ y ∈ core, u y + δ ≤ v y
  below : ∀ y ∈ O, y ∉ K → v y + δ ≤ u y

/-- Use the regularized maximum only in the patch. -/
noncomputable def richbergReplace (u v : Y → ℝ) (O : Set Y) (δ : ℝ) (y : Y) : ℝ := by
  classical
  exact if y ∈ O then smoothMax δ (u y) (v y) else u y

namespace IsRichbergPatch

variable {P S : Y → (Y → ℝ) → Prop} {u v : Y → ℝ} {core K O : Set Y} {δ ε : ℝ}

/-- Inside the patch we may use the regularized maximum locally. -/
theorem inside (h : IsRichbergPatch P S u v core K O δ ε) {y : Y} (hy : y ∈ O) :
    (fun z => smoothMax δ (u z) (v z)) =ᶠ[𝓝 y] richbergReplace u v O δ := by
  filter_upwards [h.interior.mem_nhds hy] with z hz
  simp [richbergReplace, hz]

/-- On the core the replacement agrees locally with the smooth branch. -/
theorem on_core (h : IsRichbergPatch P S u v core K O δ ε) {y : Y} (hy : y ∈ core) :
    v =ᶠ[𝓝 y] richbergReplace u v O δ := by
  filter_upwards [h.open_core.mem_nhds hy, h.inside (h.core_sub hy)] with z hz eq
  exact (smoothMax_eq_right h.width (h.above _ hz)).symm.trans eq

/-- The outer collar supplies equality on a whole neighborhood,
including at every boundary point of the patch. -/
theorem outside (h : IsRichbergPatch P S u v core K O δ ε) {y : Y} (hy : y ∉ K) :
    u =ᶠ[𝓝 y] richbergReplace u v O δ := by
  filter_upwards [h.closed.isOpen_compl.mem_nhds hy] with z hz
  by_cases ho : z ∈ O
  · exact (smoothMax_eq_left h.width (h.below z ho hz)).symm.trans (h.inside ho).eq_of_nhds
  · simp [richbergReplace, ho]

/-- The replacement lies between the old function and its translate
by the prescribed error. -/
theorem bounds (h : IsRichbergPatch P S u v core K O δ ε) (y : Y) :
    u y ≤ richbergReplace u v O δ y ∧ richbergReplace u v O δ y ≤ u y + ε := by
  have he : 0 < ε := by linarith [h.width, h.small]
  by_cases hy : y ∈ O
  · rw [← (h.inside hy).eq_of_nhds]
    refine ⟨(le_max_left _ _).trans (smoothMax.max_le h.width _ _), ?_⟩
    have lim : max (u y) (v y) ≤ u y + ε / 2 :=
      max_le (by linarith) (h.upper _ hy)
    exact (smoothMax.le_max_add h.width _ _).trans (by linarith [h.small])
  · rw [← (h.outside (mt (@h.sub y) hy)).eq_of_nhds]
    exact ⟨le_rfl, by linarith⟩

end IsRichbergPatch

end Real
