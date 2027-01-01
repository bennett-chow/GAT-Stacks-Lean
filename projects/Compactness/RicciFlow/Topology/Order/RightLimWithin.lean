/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.T5
/-!
# Right limits within a set

For `f : α → β` and `s : Set α`, `Function.rightLimWithin f s a` is the right limit of `f` at
`a` taken inside `s`. It is Mathlib's `Function.rightLim` of the restriction of `f` to the
subtype `s`, and it equals `f` off `s`.

Mathlib's `Function.rightLim` uses the *order* topology of its domain. For the subtype `s` this
agrees with the subspace topology when `s` is `OrdConnected` (`orderTopology_of_ordConnected`),
and all the limit and continuity statements below assume `[s.OrdConnected]`. Across a gap the
two topologies differ.

## Main results

* `Function.rightLimWithin_eq_of_isGreatest`: at the top of `s` the value is `f a`.
* `Function.rightLimWithin_eq_of_continuousWithinAt`: if `f` is right-continuous within `s` at
  `a ∈ s`, the value is `f a`.
* For `f` monotone on `s`: `MonotoneOn.rightLimWithin` (monotone on `s`),
  `MonotoneOn.mapsTo_rightLimWithin` (values stay in `[m, M]`), `MonotoneOn.tendsto_rightLimWithin`
  (it is the limit of `f` from the right within `s`) and
  `MonotoneOn.continuousWithinAt_rightLimWithin` (right-continuity within `s`).
-/

open Set Filter Topology

namespace Function

section Def

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

/-- The right limit of `f` within a set `s`. At a point `a ∈ s` it is Mathlib's
`Function.rightLim` of the restriction of `f` to `s`: the limit of `f x` as `x → a` from the
right inside `s`, or `f a` if there is no such limit or if `a` is isolated on the right in `s`
(for instance, if `a` is the top of `s`). Off `s` it equals `f`.

The limit is taken in the *order* topology of the subtype `s`. This agrees with the subspace
topology when `s` is `OrdConnected`, but not across a gap. For `s = [0, 1] ∪ (2, 3]` the point
`1` is isolated on the right in the subspace topology, yet `rightLimWithin id s 1 = 2`. -/
noncomputable def rightLimWithin (f : α → β) (s : Set α) (a : α) : β :=
  open scoped Classical in
  if h : a ∈ s then rightLim (s.domRestrict f) ⟨a, h⟩ else f a

variable {f : α → β} {s : Set α} {a : α}

/-- On `s`, `rightLimWithin` is the right limit of the restriction to the subtype `s`. -/
theorem rightLimWithin_of_mem (h : a ∈ s) :
    rightLimWithin f s a = rightLim (s.domRestrict f) ⟨a, h⟩ :=
  dite_eq_left h

/-- Off `s`, `rightLimWithin f s` agrees with `f`. -/
theorem rightLimWithin_of_notMem (h : a ∉ s) : rightLimWithin f s a = f a :=
  dite_eq_right h

/-- Restricted to `s`, `rightLimWithin f s` is the right limit of the restriction of `f`. -/
theorem domRestrict_rightLimWithin (f : α → β) (s : Set α) :
    s.domRestrict (rightLimWithin f s) = rightLim (s.domRestrict f) :=
  funext fun a => rightLimWithin_of_mem a.2

/-- At the top of `s`, the right limit within `s` is the value itself. -/
theorem rightLimWithin_eq_of_isGreatest (h : IsGreatest s a) : rightLimWithin f s a = f a := by
  obtain ⟨has, hup⟩ := h
  rw [rightLimWithin_of_mem has]
  exact rightLim_eq_of_isTop (f := s.domRestrict f) (a := ⟨a, has⟩) fun b => hup b.2

end Def

end Function

open Function

/-- Neighbourhoods within a set of the subtype `s` correspond to neighbourhoods within `s` in the
ambient space. -/
private lemma tendsto_domRestrict_nhdsWithin_iff {α β : Type*} [TopologicalSpace α] {f : α → β}
    {s : Set α} (a : s) (t : Set α) (l : Filter β) :
    Tendsto (s.domRestrict f) (𝓝[(↑) ⁻¹' t] a) l ↔ Tendsto f (𝓝[s ∩ t] (a : α)) l := by
  rw [← Subtype.image_preimage_coe s t, ← IsInducing.subtypeVal.map_nhdsWithin_eq,
    tendsto_map'_iff]
  rfl

/-- If `f` is right-continuous within `s` at `a ∈ s`, then its right limit within `s` at `a` is
`f a`. -/
theorem Function.rightLimWithin_eq_of_continuousWithinAt {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [TopologicalSpace β] [T2Space β] {f : α → β}
    {s : Set α} [s.OrdConnected] {a : α} (ha : a ∈ s)
    (h : ContinuousWithinAt f (s ∩ Ici a) a) : rightLimWithin f s a = f a := by
  rw [rightLimWithin_of_mem ha]
  exact ContinuousWithinAt.rightLim_eq
    ((tendsto_domRestrict_nhdsWithin_iff ⟨a, ha⟩ (Ici a) _).2 h)

private lemma MonotoneOn.monotone_domRestrict {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} {s : Set α} (hf : MonotoneOn f s) : Monotone (s.domRestrict f) :=
  monotoneOn_iff_monotone.1 hf

section Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} {s : Set α} {a b : α}

/-- The right limit within `s` of a function monotone on `s` is monotone on `s`. -/
protected theorem MonotoneOn.rightLimWithin (hf : MonotoneOn f s) :
    MonotoneOn (rightLimWithin f s) s := by
  intro a ha b hb hab
  rw [rightLimWithin_of_mem ha, rightLimWithin_of_mem hb]
  exact (hf.monotone_domRestrict).rightLim hab

/-- A function monotone on `s` lies below its right limit within `s`. -/
theorem MonotoneOn.le_rightLimWithin (hf : MonotoneOn f s) (ha : a ∈ s) :
    f a ≤ rightLimWithin f s a := by
  rw [rightLimWithin_of_mem ha]
  exact (hf.monotone_domRestrict).le_rightLim (le_refl (⟨a, ha⟩ : s))

/-- The right limit within `s` at `a` lies below every value of `f` at points of `s` above `a`. -/
theorem MonotoneOn.rightLimWithin_le (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a < b) : rightLimWithin f s a ≤ f b := by
  rw [rightLimWithin_of_mem ha]
  exact (hf.monotone_domRestrict).rightLim_le (show (⟨a, ha⟩ : s) < ⟨b, hb⟩ from hab)

/-- The right limit within `s` of a function monotone on `s` with values in `[m, M]` has values
in `[m, M]` on `s`. -/
theorem MonotoneOn.mapsTo_rightLimWithin (hf : MonotoneOn f s) {m M : β}
    (hmM : MapsTo f s (Icc m M)) : MapsTo (rightLimWithin f s) s (Icc m M) := by
  intro a ha
  refine ⟨(hmM ha).1.trans (hf.le_rightLimWithin ha), ?_⟩
  by_cases h : ∃ b ∈ s, a < b
  · obtain ⟨b, hb, hab⟩ := h
    exact (hf.rightLimWithin_le ha hb hab).trans (hmM hb).2
  · push Not at h
    rw [rightLimWithin_eq_of_isGreatest ⟨ha, h⟩]
    exact (hmM ha).2

variable [TopologicalSpace α] [OrderTopology α] [s.OrdConnected]

/-- For a function monotone on `s`, `rightLimWithin f s a` is the limit of `f` at `a` from the
right within `s`. (If `a` is the top of `s`, this filter is trivial.) -/
theorem MonotoneOn.tendsto_rightLimWithin (hf : MonotoneOn f s) (ha : a ∈ s) :
    Tendsto f (𝓝[s ∩ Ioi a] a) (𝓝 (rightLimWithin f s a)) := by
  rw [rightLimWithin_of_mem ha]
  exact (tendsto_domRestrict_nhdsWithin_iff ⟨a, ha⟩ (Ioi a) _).1
    ((hf.monotone_domRestrict).tendsto_rightLim ⟨a, ha⟩)

/-- The right limit within `s` of a function monotone on `s` is right-continuous within `s`. -/
theorem MonotoneOn.continuousWithinAt_rightLimWithin (hf : MonotoneOn f s) (ha : a ∈ s) :
    ContinuousWithinAt (rightLimWithin f s) (s ∩ Ici a) a := by
  have h := continuousWithinAt_rightLim_Ici
    ((hf.monotone_domRestrict).tendsto_rightLim (⟨a, ha⟩ : s))
  rw [← domRestrict_rightLimWithin] at h
  have h' :=
    (tendsto_domRestrict_nhdsWithin_iff (f := rightLimWithin f s) ⟨a, ha⟩ (Ici a) _).1 h
  rwa [domRestrict_rightLimWithin, ← rightLimWithin_of_mem ha] at h'

end Monotone
