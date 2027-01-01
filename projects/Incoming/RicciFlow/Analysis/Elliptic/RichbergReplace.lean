/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RichbergPatch

/-! # The invariants of one replacement -/

open Filter Set
open scoped Topology

namespace Real.IsRichbergPatch

variable {Y : Type*} [TopologicalSpace Y] {P S : Y → (Y → ℝ) → Prop}
  {u v : Y → ℝ} {core K O U : Set Y} {δ ε : ℝ}

/-- The local candidate need not be continuous near the boundary. -/
theorem continuous (h : IsRichbergPatch P S u v core K O δ ε) (hu : Continuous u) :
    Continuous (richbergReplace u v O δ) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ K
  · have ho := h.sub hy
    have hv := h.cont.continuousAt (h.interior.mem_nhds ho)
    have hc : ContinuousAt (fun z => smoothMax δ (u z) (v z)) y :=
      (smoothMax.contDiff δ).continuous.continuousAt.comp
        (f := fun z => (u z, v z)) (hu.continuousAt.prodMk_nhds hv)
    exact hc.congr_of_eventuallyEq (h.inside ho).symm
  · exact hu.continuousAt.congr_of_eventuallyEq (h.outside hy).symm

/-- Every point previously satisfying the strict condition still
satisfies it, including in the transition region. -/
theorem preserves (h : IsRichbergPatch P S u v core K O δ ε) (hp : IsMaxStableGerm P)
    (hu : ∀ y ∈ U, P y u) (y : Y) (hy : y ∈ U) : P y (richbergReplace u v O δ) := by
  by_cases hk : y ∈ K
  · exact hp.congr (h.inside (h.sub hk)) (hp.maximum h.width (hu y hy) (h.strict y (h.sub hk)))
  · exact hp.congr (h.outside hk) (hu y hy)

/-- Smoothness is acquired throughout the core and retained wherever
it was already present. -/
theorem improves (h : IsRichbergPatch P S u v core K O δ ε) (hs : IsMaxStableGerm S)
    (y : Y) (hy : y ∈ core ∨ S y u) : S y (richbergReplace u v O δ) := by
  rcases hy with hy | hy
  · exact hs.congr (h.on_core hy) (h.smooth y (h.core_sub hy))
  by_cases hk : y ∈ K
  · exact hs.congr (h.inside (h.sub hk)) (hs.maximum h.width hy (h.smooth y (h.sub hk)))
  · exact hs.congr (h.outside hk) hy

end Real.IsRichbergPatch
