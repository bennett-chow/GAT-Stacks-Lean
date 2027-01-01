/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinSingularObstruction
public import Smoothability.Topology.CechSingularNaturality
public import Smoothability.Topology.CentralExtensionCechNaturality

/-! # Refinement invariance of the actual singular Spin obstruction

The singular class of a fixed SO transition cocycle is unchanged when its actual transition
functions and lifts are restricted to a refined open cover. Lift independence also allows any
other continuous lifts of those restricted transitions.
-/

public section
noncomputable section
open CategoryTheory TopologicalSpace TauCeti

namespace Smoothability
variable {X : Type} [TopologicalSpace X] {ι κ : Type}
  (U : ι → Opens X) (V : κ → Opens X)
  (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ j, (V j : Set X) = Set.univ)
  (r : ι → κ) (hr : ∀ i, (U i : Set X) ⊆ V (r i))

/-- The ordinary mod-two singular image of a Čech class is invariant under refinement. -/
theorem cechToModTwoSingularCohomology_refinement (n : ℕ)
    (c : CechContinuousCohomology (R := ℤ) (A := ZMod 2) (fun j => (V j : Set X)) n) :
    cechToModTwoSingularCohomology U hU n
      (cechCoveredCohomologyMap (R := ℤ) (fun i => (U i : Set X))
        (fun j => (V j : Set X)) (ContinuousMap.id X) r hr n c) =
          cechToModTwoSingularCohomology V hV n c := by
  have h := ConcreteCategory.congr_hom
    (continuousCechToSingularCohomology_refinement (X := TopCat.of X)
      (R := ℤ) (A := ZMod 2) V hV U hU r hr n) c
  exact congrArg (integralChainsCoefficientCohomologyEquiv (ZMod 2) X n) h

variable (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun j => (V j : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun j => (V j : Set X)) g)
  (l : CechContinuousCochain (fun j => (V j : Set X)) (spinGroup (realCliffordForm n 0)) 1)
  (hl : ∀ (a : Fin 2 → κ) (x : cechOverlap (fun j => (V j : Set X)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)

/-- The actual singular Spin obstruction is unchanged on a refined open cover. -/
theorem spinSingularObstruction_refinement :
    spinSingularObstruction U hU n
      (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) r hr 1 g)
      (IsCechOneCocycle.coveredPullback (fun i => (U i : Set X))
        (fun j => (V j : Set X)) (ContinuousMap.id X) r hr g hg)
      (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) r hr 1 l)
      (cechCoveredLift_rightHom (fun i => (U i : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) r hr _ g l hl) =
        spinSingularObstruction V hV n g hg l hl := by
  change cechToModTwoSingularCohomology U hU 2
    (cechLiftObstructionClass _ _ _ _ _ _ _ _) =
      cechToModTwoSingularCohomology V hV 2
        (cechLiftObstructionClass _ _ _ _ _ _ _ _)
  exact (congrArg (cechToModTwoSingularCohomology U hU 2)
    (cechLiftObstructionClass_coveredPullback (fun i => (U i : Set X))
      (fun j => (V j : Set X)) (ContinuousMap.id X) r hr
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) (realSpinKernel_isEmbedding n)
      (realSpinKernel_central n) g hg l hl)).trans
        (cechToModTwoSingularCohomology_refinement U V hU hV r hr 2 _)

end Smoothability
