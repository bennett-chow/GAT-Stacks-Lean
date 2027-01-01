/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.SpinRefinementIndependence
public import Smoothability.Topology.SpinSingularNaturality
/-! # Pullback naturality of constructed manifold Spin obstructions. -/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability

/-- The inverse images of an actual open cover form an actual open cover. -/
theorem opens_preimage_isCover {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : ι → Opens Y) (hU : ⋃ i, (U i : Set Y) = Set.univ) :
    ⋃ i, ((Opens.comap f (U i) : Opens X) : Set X) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ (f x))
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

variable (E : Type) {X Y ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
  (U : ι → Opens X) (V : κ → Opens Y) (n : ℕ) [NeZero n]
  (f : C(X, Y)) (r : ι → κ) (hr : ∀ i, Set.MapsTo f (U i) (V (r i)))
  (g : CechContinuousCochain (fun i => (V i : Set Y))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (V i : Set Y)) g)

local notation "gX" => cechCoveredPullback (fun i => (U i : Set X))
  (fun i => (V i : Set Y)) f r hr 1 g
local notation "hgX" => hg.coveredPullback (fun i => (U i : Set X))
  (fun i => (V i : Set Y)) f r hr g

include E in
/-- The singular class on any constructed refinement commutes with the original base map.
Only the source needs a real charted-space model; both refinements are actual data. -/
theorem SpinCoverRefinement.obstruction_natural
    (D : SpinCoverRefinement U n gX) (F : SpinCoverRefinement V n g) :
    D.obstruction hgX = singularModuleCohomologyMap (ZMod 2) 2 f (F.obstruction hg) := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let P := fun j => Opens.comap f (F.cover j)
  have hP := opens_preimage_isCover f F.cover F.isCover
  obtain ⟨W, a, b, hW, ha, hb, hWc⟩ := exists_contractible_common_refinement E
    D.cover D.isCover P hP
  let : ∀ x, ContractibleSpace (W x) := hWc
  let V' := fun j => Opens.comap f (V j)
  let gf := cechCoveredPullback (fun j => (V' j : Set X)) (fun j => (V j : Set Y))
    f id (fun _ _ hx => hx) 1 g
  have hgf := hg.coveredPullback (fun j => (V' j : Set X)) (fun j => (V j : Set Y))
    f id (fun _ _ hx => hx) g
  let ra := r ∘ D.index ∘ a
  let sb := F.index ∘ b
  have hra : ∀ i, (W i : Set X) ⊆ V' (ra i) :=
    fun i x hx => hr _ (D.subset _ (ha _ hx))
  have hsb : ∀ i, (W i : Set X) ⊆ V' (sb i) :=
    fun i x hx => F.subset _ (hb _ hx)
  have hfb : ∀ i, Set.MapsTo f (W i) (F.cover (b i)) := hb
  let l := cechCoveredPullback (fun i => (W i : Set X))
    (fun i => (D.cover i : Set X)) (ContinuousMap.id X) a ha 1 D.lifts
  let m := cechCoveredPullback (fun i => (W i : Set X))
    (fun i => (F.cover i : Set Y)) f b hfb 1 F.lifts
  have hl := cechCoveredLift_rightHom (fun i => (W i : Set X))
    (fun i => (D.cover i : Set X)) (ContinuousMap.id X) a ha
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) D.transitions D.lifts D.projects
  have hm := cechCoveredLift_rightHom (fun i => (W i : Set X))
    (fun i => (F.cover i : Set Y)) f b hfb
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) F.transitions F.lifts F.projects
  have hi := spinSingularObstruction_refinement_index_independent V' W hW n gf hgf
    ra sb hra hsb l m hl hm
  have hD := spinSingularObstruction_refinement W D.cover hW D.isCover a ha n
    D.transitions (D.transitions_isCocycle hgX) D.lifts D.projects
  have hF := spinSingularObstruction_natural W F.cover hW F.isCover f b hfb n
    F.transitions (F.transitions_isCocycle hg) F.lifts F.projects
  exact hD.symm.trans (hi.symm.trans hF)

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
  [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]

/-- The internally constructed obstruction is natural for actual continuous maps
between compact real manifolds and their specified transition cocycles. -/
theorem manifoldSpinTransitionObstruction_natural
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ j, (V j : Set Y) = Set.univ) :
    manifoldSpinTransitionObstruction E U n gX hgX hU =
      singularModuleCohomologyMap (ZMod 2) 2 f
        (manifoldSpinTransitionObstruction F V n g hg hV) := by
  let D := Classical.choice (nonempty_spinCoverRefinement E U hU n gX)
  let A := Classical.choice (nonempty_spinCoverRefinement F V hV n g)
  rw [manifoldSpinTransitionObstruction_eq E U n gX hgX hU D,
    manifoldSpinTransitionObstruction_eq F V n g hg hV A]
  exact SpinCoverRefinement.obstruction_natural E U V n f r hr g hg D A

end Smoothability
