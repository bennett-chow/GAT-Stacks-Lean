/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.SpinCoverRefinement
public import Smoothability.Topology.SpinRefinementIndex
public import Smoothability.Topology.SpinSingularRefinement
/-! # Independence of the singular Spin obstruction from the constructed refinement. -/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability
variable (V : Type) {X ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X]
  (U : ι → Opens X) (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)

include V in
/-- Any two constructed contractible refinements compute the same original singular class.
The proof compares both on a common actual refinement and lifts the intervening frame changes. -/
theorem SpinCoverRefinement.obstruction_independent
    (D F : SpinCoverRefinement U n g) : D.obstruction hg = F.obstruction hg := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace V X
  obtain ⟨W, r, s, hW, hr, hs, hWc⟩ := exists_contractible_common_refinement V
    D.cover D.isCover F.cover F.isCover
  let : ∀ x, ContractibleSpace (W x) := hWc
  let l := cechCoveredPullback (fun i => (W i : Set X))
    (fun i => (D.cover i : Set X)) (ContinuousMap.id X) r hr 1 D.lifts
  let m := cechCoveredPullback (fun i => (W i : Set X))
    (fun i => (F.cover i : Set X)) (ContinuousMap.id X) s hs 1 F.lifts
  have hl := cechCoveredLift_rightHom (fun i => (W i : Set X))
    (fun i => (D.cover i : Set X)) (ContinuousMap.id X) r hr
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) D.transitions D.lifts D.projects
  have hm := cechCoveredLift_rightHom (fun i => (W i : Set X))
    (fun i => (F.cover i : Set X)) (ContinuousMap.id X) s hs
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) F.transitions F.lifts F.projects
  have hi := spinSingularObstruction_refinement_index_independent U W hW n g hg
    (D.index ∘ r) (F.index ∘ s) (fun i => (hr i).trans (D.subset (r i)))
    (fun i => (hs i).trans (F.subset (s i))) l m hl hm
  have hD := spinSingularObstruction_refinement W D.cover hW D.isCover r hr n
    D.transitions (D.transitions_isCocycle hg) D.lifts D.projects
  have hF := spinSingularObstruction_refinement W F.cover hW F.isCover s hs n
    F.transitions (F.transitions_isCocycle hg) F.lifts F.projects
  exact hD.symm.trans (hi.symm.trans hF)

/-- If the original cover already has continuous lifts, the constructed refined class
agrees with its original fixed-cover singular obstruction. -/
theorem SpinCoverRefinement.obstruction_eq_original
    (hU : ⋃ i, (U i : Set X) = Set.univ) (D : SpinCoverRefinement U n g)
    (l : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
    (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x) :
    D.obstruction hg = spinSingularObstruction U hU n g hg l hl := by
  let l' := cechCoveredPullback (fun i => (D.cover i : Set X)) (fun i => (U i : Set X))
    (ContinuousMap.id X) D.index D.subset 1 l
  have hl' := cechCoveredLift_rightHom (fun i => (D.cover i : Set X))
    (fun i => (U i : Set X)) (ContinuousMap.id X) D.index D.subset
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) g l hl
  exact (spinSingularObstruction_independent D.cover D.isCover n D.transitions
    (D.transitions_isCocycle hg) D.lifts D.projects l' hl').symm.trans
      (spinSingularObstruction_refinement D.cover U D.isCover hU D.index D.subset n g hg l hl)

variable [T2Space X] [CompactSpace X] (hU : ⋃ i, (U i : Set X) = Set.univ)

/-- The original singular obstruction of an SO transition cocycle on a compact real manifold.
Initial lifts and a contractible refinement are constructed; the result is independent of both. -/
@[expose] def manifoldSpinTransitionObstruction : singularModuleCohomology (ZMod 2) 2 X :=
  (Classical.choice (nonempty_spinCoverRefinement V U hU n g)).obstruction hg

/-- Every admissible actual refinement computes the same constructed obstruction. -/
theorem manifoldSpinTransitionObstruction_eq (D : SpinCoverRefinement U n g) :
    manifoldSpinTransitionObstruction V U n g hg hU = D.obstruction hg :=
  SpinCoverRefinement.obstruction_independent V U n g hg _ D

/-- The constructed class vanishes exactly when the original SO transitions, restricted
to any constructed refinement, admit genuine continuous Spin cocycle lifts. -/
theorem manifoldSpinTransitionObstruction_eq_zero_iff (D : SpinCoverRefinement U n g) :
    manifoldSpinTransitionObstruction V U n g hg hU = 0 ↔
      ∃ m : CechContinuousCochain (fun x => (D.cover x : Set X))
          (spinGroup (realCliffordForm n 0)) 1,
        (∀ (a : Fin 2 → X) (w : cechOverlap (fun x => (D.cover x : Set X)) a),
          (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a w) =
            D.transitions a w) ∧ IsCechOneCocycle (fun x => (D.cover x : Set X)) m := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace V X
  rw [manifoldSpinTransitionObstruction_eq V U n g hg hU D]
  exact D.obstruction_eq_zero_iff hg

/-- Any continuous lifts on the original cover compute the internally constructed class. -/
theorem manifoldSpinTransitionObstruction_eq_of_lifts
    (l : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
    (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x) :
    manifoldSpinTransitionObstruction V U n g hg hU =
      spinSingularObstruction U hU n g hg l hl :=
  SpinCoverRefinement.obstruction_eq_original U n g hg hU _ l hl

end Smoothability
