/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinCechObstruction
public import Smoothability.Topology.CechCoveringLifts
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Compact

/-! # Actual continuous Spin lifts on simply connected double intersections -/

public section
noncomputable section
open TopologicalSpace Topology TauCeti

namespace Smoothability
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {ι : Type}
  (U : ι → Opens X)

/-- A continuous map from a simply connected nonempty overlap lifts through the original Spin
cover. Empty intersections are handled without a nonemptiness assumption. -/
theorem exists_spinCechLifts_of_simplyConnected (n : ℕ) [NeZero n]
    (g : CechContinuousCochain (fun i => (U i : Set X))
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
    (hsc : ∀ a : Fin 2 → ι, Nonempty (cechOverlap (fun i => (U i : Set X)) a) →
      SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a)) :
    ∃ l : CechContinuousCochain (fun i => (U i : Set X))
        (spinGroup (realCliffordForm n 0)) 1,
      ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
        (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x :=
  exists_cechCoveringLifts_of_simplyConnected U _
    (CliffordAlgebra.isCoveringMap_realCliffordSpinDoubleCoverZero_rightHom n)
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom_surjective 1 g hsc

end Smoothability
