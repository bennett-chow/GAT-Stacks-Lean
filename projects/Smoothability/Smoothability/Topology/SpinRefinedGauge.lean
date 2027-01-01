/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.SpinRefinementIndependence
/-! # Independence of the constructed manifold obstruction from continuous local frames. -/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability
variable (E : Type) {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [CompactSpace X]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (b : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 0)

/-- Every continuous change of local SO frames preserves the internally constructed
singular obstruction. Its needed Spin lifts are constructed on a contractible refinement. -/
theorem manifoldSpinTransitionObstruction_gaugeTransform :
    manifoldSpinTransitionObstruction E U n (cechGaugeTransform _ b g)
      (hg.gaugeTransform _ b g) hU = manifoldSpinTransitionObstruction E U n g hg hU := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let D := Classical.choice (nonempty_spinCoverRefinement E U hU n g)
  let : ∀ i, ContractibleSpace (D.cover i) := D.contractible
  let b' := cechCoveredPullback (fun i => (D.cover i : Set X))
    (fun i => (U i : Set X)) (ContinuousMap.id X) D.index D.subset 0 b
  obtain ⟨k, hk⟩ := exists_cechCoveringLifts_zero_of_contractible D.cover _
    (CliffordAlgebra.isCoveringMap_realCliffordSpinDoubleCoverZero_rightHom n)
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom_surjective b'
  let F : SpinCoverRefinement U n (cechGaugeTransform _ b g) :=
    { cover := D.cover
      index := D.index
      isCover := D.isCover
      contractible := D.contractible
      subset := D.subset
      lifts := cechGaugeTransform _ k D.lifts
      projects := cechGaugeTransform_rightHom _ _ D.transitions D.lifts D.projects b' k hk }
  rw [manifoldSpinTransitionObstruction_eq E U n _ _ hU F,
    manifoldSpinTransitionObstruction_eq E U n g hg hU D]
  exact spinSingularObstruction_gaugeTransform D.cover D.isCover n D.transitions
    (D.transitions_isCocycle hg) D.lifts D.projects b' k hk

end Smoothability
