/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CechRefinementGauge
public import Smoothability.Topology.CechContractibleLifts
public import Smoothability.Topology.SpinSingularGauge
public import Smoothability.Topology.CentralExtensionCechNaturality
/-! # Independence from the chosen original frame on a contractible refinement. -/
public section
noncomputable section
open TopologicalSpace TauCeti
namespace Smoothability

/-- Equal original SO transitions compute the same singular class with any actual lifts. -/
theorem spinSingularObstruction_congr
    {X ι : Type} [TopologicalSpace X]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) [NeZero n]
    (g g' : CechContinuousCochain (fun i => (U i : Set X))
      (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
    (hg' : IsCechOneCocycle (fun i => (U i : Set X)) g')
    (l l' : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
    (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)
    (hl' : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l' a x) = g' a x)
    (heq : g = g') :
    spinSingularObstruction U hU n g hg l hl = spinSingularObstruction U hU n g' hg' l' hl' := by
  subst g'
  exact (spinSingularObstruction_independent U hU n g hg l hl l' hl').symm

variable {X ι κ : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  (U : ι → Opens X) (W : κ → Opens X) (hW : ⋃ i, (W i : Set X) = Set.univ)
  [∀ i, ContractibleSpace (W i)] (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (r s : κ → ι) (hr : ∀ i, (W i : Set X) ⊆ U (r i))
  (hs : ∀ i, (W i : Set X) ⊆ U (s i))

local notation "gR" => cechCoveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
  (ContinuousMap.id X) r hr 1 g
local notation "gS" => cechCoveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
  (ContinuousMap.id X) s hs 1 g

/-- Assigning a refined domain to a different original chart leaves the singular Spin
obstruction unchanged. Actual lifts of the resulting frame changes are constructed. -/
theorem spinSingularObstruction_refinement_index_independent
    (l m : CechContinuousCochain (fun i => (W i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
    (hl : ∀ (a : Fin 2 → κ) (x : cechOverlap (fun i => (W i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = gR a x)
    (hm : ∀ (a : Fin 2 → κ) (x : cechOverlap (fun i => (W i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a x) = gS a x) :
    spinSingularObstruction W hW n gS
      (hg.coveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
      (ContinuousMap.id X) s hs g) m hm =
      spinSingularObstruction W hW n gR
        (hg.coveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
      (ContinuousMap.id X) r hr g) l hl := by
  let b := cechRefinementGauge U g W r s hr hs
  obtain ⟨k, hk⟩ := exists_cechCoveringLifts_zero_of_contractible W _
    (CliffordAlgebra.isCoveringMap_realCliffordSpinDoubleCoverZero_rightHom n)
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom_surjective b
  have hR := hg.coveredPullback (fun i => (W i : Set X)) (fun i => (U i : Set X))
    (ContinuousMap.id X) r hr g
  let l' := cechGaugeTransform (fun i => (W i : Set X)) k l
  have hl' := cechGaugeTransform_rightHom (fun i => (W i : Set X))
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) gR l hl b k hk
  calc
    _ = spinSingularObstruction W hW n (cechGaugeTransform _ b gR)
        (hR.gaugeTransform _ b gR) l' hl' :=
      spinSingularObstruction_congr W hW n gS _ _ _ m l' hm hl'
        (cechCoveredPullback_eq_gaugeTransform U g W r s hr hs hg)
    _ = _ := spinSingularObstruction_gaugeTransform W hW n gR hR l hl b k hk

end Smoothability
