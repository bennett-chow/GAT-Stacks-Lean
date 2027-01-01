/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNervePoint
public import Smoothability.Topology.ModuleFirstCohomology

/-! # The degree-one cover hypothesis follows from simply connected repeated intersections -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace

namespace Smoothability
variable {X ι : Type} [TopologicalSpace X] (U : ι → Opens X)

/-- A repeated intersection is homeomorphic to the original cover member, by the identity on
its actual points and with its original subspace topology. -/
@[expose] def cechConstantOverlapHomeomorph (n : ℕ) (i : ι) :
    cechOverlap (fun i => (U i : Set X)) (fun _ : Fin (n + 1) => i) ≃ₜ U i where
  toFun x := ⟨x.1, x.2 0⟩
  invFun x := ⟨x.1, fun _ => x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The repeated-intersection homeomorphism preserves the original ambient point. -/
theorem cechConstantOverlapHomeomorph_val (n : ℕ) (i : ι)
    (x : cechOverlap (fun i => (U i : Set X)) (fun _ : Fin (n + 1) => i)) :
    (cechConstantOverlapHomeomorph U n i x).1 = x.1 := rfl

variable (hsc : ∀ a : Fin 2 → ι, Nonempty (cechOverlap (fun i => (U i : Set X)) a) →
    SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a))

include hsc in
/-- Since repeated indices are included, each nonempty cover member is simply connected. -/
theorem cechCoverMember_simplyConnected (i : ι) (hi : Nonempty (U i)) :
    SimplyConnectedSpace (U i) := by
  have := hsc (fun _ => i) (hi.map (cechConstantOverlapHomeomorph U 1 i).symm)
  exact (cechConstantOverlapHomeomorph U 1 i).symm.toHomotopyEquiv.simplyConnectedSpace

include hsc in
/-- Simply connected nonempty double intersections already imply the degree-one vanishing
needed by the singular obstruction criterion, including empty cover members. -/
theorem cechCoverMember_firstCohomology_isZero (k : Type) [CommRing k] (i : ι) :
    IsZero (singularModuleCohomology k 1 (U i)) := by
  classical
  by_cases hi : Nonempty (U i)
  · have := cechCoverMember_simplyConnected U hsc i hi
    exact isZero_singularModuleCohomology_one_of_simplyConnected k (U i)
  · have : IsEmpty (U i) := ⟨fun x => hi ⟨x⟩⟩
    exact isZero_singularModuleCohomology_one_of_isEmpty k (U i)

end Smoothability
