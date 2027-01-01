/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CechCoveringLifts
public import Smoothability.Topology.CechSimplyConnectedCover
public import Mathlib.Topology.Homotopy.Contractible
/-! # Local frame-change lifts on contractible cover domains. -/
public section
noncomputable section
open TopologicalSpace
namespace Smoothability

/-- Any continuous change of local frames on contractible original cover members
lifts through a surjective covering. This is a degree-zero assertion and imposes
no condition on double intersections. -/
theorem exists_cechCoveringLifts_zero_of_contractible
    {X ι E Y : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace E] [TopologicalSpace Y]
    (U : ι → Opens X) [∀ i, ContractibleSpace (U i)]
    (p : E → Y) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (g : CechContinuousCochain (fun i => (U i : Set X)) Y 0) :
    ∃ l : CechContinuousCochain (fun i => (U i : Set X)) E 0,
      ∀ (a : Fin 1 → ι) (x : cechOverlap (fun i => (U i : Set X)) a), p (l a x) = g a x := by
  apply exists_cechCoveringLifts_of_simplyConnected U p hp hs 0 g
  intro a _
  let e : cechOverlap (fun i => (U i : Set X)) a ≃ₜ U (a 0) := {
    toFun := fun x => ⟨x.val, x.property 0⟩
    invFun := fun x => ⟨x.val, fun i => by
      change x.val ∈ U (a i)
      rw [Fin.eq_zero i]
      exact x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

end Smoothability
