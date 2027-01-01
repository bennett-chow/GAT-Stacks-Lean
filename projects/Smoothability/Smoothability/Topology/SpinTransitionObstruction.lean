/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinCechLifts
public import Smoothability.Topology.SpinSingularCriterion
public import Smoothability.Topology.CechSimplyConnectedCover

/-! # A singular Spin obstruction defined from the original SO transitions

Continuous lifts are constructed from the actual covering-space theorem. Independence of those
lifts makes the resulting ordinary mod-two singular class canonical for the specified transition
cocycle and cover. The vanishing criterion produces continuous Spin transition functions.
-/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace TauCeti

namespace Smoothability
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {ι : Type}
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)
  (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (hsc : ∀ a : Fin 2 → ι, Nonempty (cechOverlap (fun i => (U i : Set X)) a) →
    SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a))

/-- The actual singular lifting obstruction, defined using only SO transitions and the
specified simply connected double intersections. Continuous Spin lifts are constructed. -/
@[expose] def spinTransitionObstruction : singularModuleCohomology (ZMod 2) 2 X :=
  spinSingularObstruction U hU n g hg
    (exists_spinCechLifts_of_simplyConnected U n g hsc).choose
    (exists_spinCechLifts_of_simplyConnected U n g hsc).choose_spec

/-- Every continuous lift family computes the same singular class as the constructed lifts. -/
theorem spinTransitionObstruction_eq_of_lifts
    (l : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
    (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x) :
    spinTransitionObstruction U hU n g hg hsc = spinSingularObstruction U hU n g hg l hl :=
  (spinSingularObstruction_independent U hU n g hg
    (exists_spinCechLifts_of_simplyConnected U n g hsc).choose
    (exists_spinCechLifts_of_simplyConnected U n g hsc).choose_spec l hl).symm

/-- The class defined from SO transitions vanishes exactly when those transitions admit actual
continuous Spin lifts satisfying the triple-overlap law. Repeated intersections supply the
required first-cohomology vanishing internally. -/
theorem spinTransitionObstruction_eq_zero_iff :
    spinTransitionObstruction U hU n g hg hsc = 0 ↔
      ∃ m : CechContinuousCochain (fun i => (U i : Set X))
          (spinGroup (realCliffordForm n 0)) 1,
        (∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
          (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a x) = g a x) ∧
            IsCechOneCocycle (fun i => (U i : Set X)) m :=
  spinSingularObstruction_eq_zero_iff U hU n g hg
    (exists_spinCechLifts_of_simplyConnected U n g hsc).choose
    (exists_spinCechLifts_of_simplyConnected U n g hsc).choose_spec
    (cechCoverMember_firstCohomology_isZero U hsc (ZMod 2))

end Smoothability
