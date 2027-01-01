/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinTransitionObstruction
public import Smoothability.Topology.SpinSingularRefinement

/-! # Refinement invariance with no caller-supplied Spin lifts -/

public section
noncomputable section
open TopologicalSpace TauCeti

namespace Smoothability
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {ι κ : Type}
  (U : ι → Opens X) (V : κ → Opens X)
  (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ j, (V j : Set X) = Set.univ)
  (r : ι → κ) (hr : ∀ i, (U i : Set X) ⊆ V (r i))
  (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun j => (V j : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun j => (V j : Set X)) g)
  (hscU : ∀ a : Fin 2 → ι, Nonempty (cechOverlap (fun i => (U i : Set X)) a) →
    SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a))
  (hscV : ∀ a : Fin 2 → κ, Nonempty (cechOverlap (fun j => (V j : Set X)) a) →
    SimplyConnectedSpace (cechOverlap (fun j => (V j : Set X)) a))

/-- Restricting the original SO transitions to a refined cover leaves their actual singular
obstruction unchanged. Both choices of initial Spin lifts are constructed internally. -/
theorem spinTransitionObstruction_refinement :
    spinTransitionObstruction U hU n
      (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) r hr 1 g)
      (IsCechOneCocycle.coveredPullback (fun i => (U i : Set X))
        (fun j => (V j : Set X)) (ContinuousMap.id X) r hr g hg) hscU =
      spinTransitionObstruction V hV n g hg hscV := by
  obtain ⟨l, hl⟩ := exists_spinCechLifts_of_simplyConnected V n g hscV
  rw [spinTransitionObstruction_eq_of_lifts V hV n g hg hscV l hl,
    spinTransitionObstruction_eq_of_lifts U hU n _ _ hscU
      (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) r hr 1 l)
      (cechCoveredLift_rightHom (fun i => (U i : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) r hr _ g l hl)]
  exact spinSingularObstruction_refinement U V hU hV r hr n g hg l hl

end Smoothability
