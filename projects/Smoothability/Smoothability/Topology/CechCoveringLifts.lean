/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNervePoint
public import Mathlib.Topology.Homotopy.Lifting

/-! # Continuous lifts of Čech coefficients through an actual covering map -/

public section
noncomputable section
open TopologicalSpace

namespace Smoothability
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {ι : Type}
  (U : ι → Opens X) {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]

/-- Simply connected nonempty intersections allow every specified continuous coefficient to lift
through a surjective covering. Empty intersections require no chosen point in either group. -/
theorem exists_cechCoveringLifts_of_simplyConnected (p : E → Y) (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (n : ℕ)
    (g : CechContinuousCochain (fun i => (U i : Set X)) Y n)
    (hsc : ∀ a : Fin (n + 1) → ι, Nonempty (cechOverlap (fun i => (U i : Set X)) a) →
      SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a)) :
    ∃ l : CechContinuousCochain (fun i => (U i : Set X)) E n,
      ∀ (a : Fin (n + 1) → ι) (x : cechOverlap (fun i => (U i : Set X)) a), p (l a x) = g a x := by
  classical
  have hl (a : Fin (n + 1) → ι) :
      ∃ l : C(cechOverlap (fun i => (U i : Set X)) a, E), ∀ x, p (l x) = g a x := by
    by_cases hne : Nonempty (cechOverlap (fun i => (U i : Set X)) a)
    · have := hsc a hne
      have := cechOverlap_locallyPathConnectedSpace (X := TopCat.of X) U a
      let x := Classical.choice hne
      obtain ⟨s, hps⟩ := hs (g a x)
      obtain ⟨l, hl, _⟩ := hp.existsUnique_continuousMap_lifts (g a) x s hps
      exact ⟨l, fun y => congrFun hl.2 y⟩
    · exact ⟨⟨fun x => (hne ⟨x⟩).elim,
        continuous_iff_continuousAt.mpr (fun x => (hne ⟨x⟩).elim)⟩, fun x => (hne ⟨x⟩).elim⟩
  choose l hl using hl
  exact ⟨l, hl⟩

end Smoothability
