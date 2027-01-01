/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CechCoveringRefinement
public import Smoothability.Topology.SpinSingularCriterion
public import Smoothability.Topology.CentralExtensionCechNaturality
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Compact
/-! # Constructed contractible Spin refinements and their singular obstruction criterion.

The data records actual open subsets, the original cover inclusions and continuous lifts
of the restricted SO transition functions. No cocycle law is assumed for these initial lifts.
-/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability
variable {X ι : Type} [TopologicalSpace X]

/-- A contractible open refinement on which the actual SO transitions have initial Spin lifts.
The lifts need not satisfy the cocycle law; their genuine defect defines the obstruction. -/
structure SpinCoverRefinement (U : ι → Opens X) (n : ℕ) [NeZero n]
    (g : CechContinuousCochain (fun i => (U i : Set X))
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1) where
  /-- The actual refined open domains, indexed by base points. -/
  cover : X → Opens X
  /-- Each refined domain is assigned to an original domain. -/
  index : X → ι
  /-- The refined domains cover the original base. -/
  isCover : ⋃ x, (cover x : Set X) = Set.univ
  /-- Every refined domain is contractible as an actual subspace. -/
  contractible : ∀ x, ContractibleSpace (cover x)
  /-- Each refined domain lies in its assigned original domain. -/
  subset : ∀ x, (cover x : Set X) ⊆ U (index x)
  /-- Actual continuous lifts on all double overlaps. -/
  lifts : CechContinuousCochain (fun x => (cover x : Set X))
    (spinGroup (realCliffordForm n 0)) 1
  /-- Projection recovers the original transitions after actual restriction. -/
  projects : ∀ (a : Fin 2 → X) (w : cechOverlap (fun x => (cover x : Set X)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (lifts a w) =
      cechCoveredPullback (fun x => (cover x : Set X)) (fun i => (U i : Set X))
        (ContinuousMap.id X) index subset 1 g a w

/-- Compact real manifolds supply all of the refinement data from their actual topology and
SO transitions. No simply connected overlap or initial Spin-lift premise is required. -/
theorem nonempty_spinCoverRefinement
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X]
    [T2Space X] [CompactSpace X]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) [NeZero n]
    (g : CechContinuousCochain (fun i => (U i : Set X))
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1) :
    Nonempty (SpinCoverRefinement U n g) := by
  obtain ⟨W, r, hW, hWc, hWU, l, hl⟩ :=
    exists_contractible_refinement_cechCoveringLifts (V := V) U hU _
      (CliffordAlgebra.isCoveringMap_realCliffordSpinDoubleCoverZero_rightHom n)
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom_surjective g
  exact ⟨⟨W, r, hW, hWc, hWU, l, hl⟩⟩

namespace SpinCoverRefinement
variable {U : ι → Opens X} {n : ℕ} [NeZero n]
  {g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1}
  (D : SpinCoverRefinement U n g)

/-- The original transition functions restricted to this actual refinement. -/
@[expose] def transitions : CechContinuousCochain (fun x => (D.cover x : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1 :=
  cechCoveredPullback (fun x => (D.cover x : Set X)) (fun i => (U i : Set X))
    (ContinuousMap.id X) D.index D.subset 1 g

/-- The actual restricted transitions retain the original cocycle law. -/
theorem transitions_isCocycle (hg : IsCechOneCocycle (fun i => (U i : Set X)) g) :
    IsCechOneCocycle (fun x => (D.cover x : Set X)) D.transitions :=
  hg.coveredPullback (fun x => (D.cover x : Set X)) (fun i => (U i : Set X))
    (ContinuousMap.id X) D.index D.subset g

/-- The original singular class of the actual lift defect on this specified refinement. -/
@[expose] def obstruction (hg : IsCechOneCocycle (fun i => (U i : Set X)) g) :
    singularModuleCohomology (ZMod 2) 2 X :=
  spinSingularObstruction D.cover D.isCover n D.transitions (D.transitions_isCocycle hg)
    D.lifts D.projects

/-- Vanishing produces genuine continuous Spin transition functions on the constructed cover.
Contractibility of its domains supplies first-cohomology vanishing internally. -/
theorem obstruction_eq_zero_iff [LocallyPathConnectedSpace X]
    (hg : IsCechOneCocycle (fun i => (U i : Set X)) g) :
    D.obstruction hg = 0 ↔
      ∃ m : CechContinuousCochain (fun x => (D.cover x : Set X))
          (spinGroup (realCliffordForm n 0)) 1,
        (∀ (a : Fin 2 → X) (w : cechOverlap (fun x => (D.cover x : Set X)) a),
          (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a w) =
            D.transitions a w) ∧ IsCechOneCocycle (fun x => (D.cover x : Set X)) m := by
  let : ∀ x, ContractibleSpace (D.cover x) := D.contractible
  exact spinSingularObstruction_eq_zero_iff_of_contractible D.cover D.isCover n
    D.transitions (D.transitions_isCocycle hg) D.lifts D.projects

end SpinCoverRefinement
end Smoothability
