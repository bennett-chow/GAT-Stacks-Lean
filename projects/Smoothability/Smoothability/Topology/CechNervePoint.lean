/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechOverlapNerve
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! # Recovering an actual nerve point from its original intersection -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

/-- A point of the actual nerve is recovered from its own cover indices and ambient point. -/
theorem cechOverlapToNerve_recover (n : ℕ) (x : CechNerveSpace U n) :
    cechOverlapToNerve U (fun i => (cechNerveComponent U n i x).1)
      ⟨cechNerveBase U n x, fun i => cechNerveBase_mem U n i x⟩ = x := by
  apply Concrete.limit_ext
  intro j
  cases j with
  | none => exact cechOverlapToNerve_base U _ _
  | some i =>
      change cechNerveComponent U n i (cechOverlapToNerve U _ _) = cechNerveComponent U n i x
      rw [cechOverlapToNerve_component]
      have h : (⟨cechNerveBase U n x, cechNerveBase_mem U n i x⟩ :
          U (cechNerveComponent U n i x).1) = (cechNerveComponent U n i x).2 :=
        Subtype.ext (cechNerveComponent_base U n i x).symm
      exact congrArg (Sigma.mk (cechNerveComponent U n i x).1) h

/-- Finite intersections of the original open cover are open in the original space. -/
theorem cechOverlap_isOpen {n : ℕ} (a : Fin (n + 1) → ι) :
    IsOpen (cechOverlap (fun i => (U i : Set X)) a) := by
  have h : cechOverlap (fun i => (U i : Set X)) a = ⋂ i, (U (a i) : Set X) := by
    ext x
    simp only [cechOverlap, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite (fun i => (U (a i)).isOpen)

/-- The original intersections inherit local path connectedness from the covered space. -/
theorem cechOverlap_locallyPathConnectedSpace [LocallyPathConnectedSpace X]
    {n : ℕ} (a : Fin (n + 1) → ι) :
    LocallyPathConnectedSpace (cechOverlap (fun i => (U i : Set X)) a) :=
  (cechOverlap_isOpen U a).locallyPathConnectedSpace

end Smoothability
