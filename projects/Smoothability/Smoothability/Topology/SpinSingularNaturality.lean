/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinSingularObstruction
public import Smoothability.Topology.CechSingularNaturality
public import Smoothability.Topology.CentralExtensionCechNaturality
public import Smoothability.Topology.IntegralChainsCoefficientNaturality

/-! # Continuous pullback naturality of the actual singular Spin obstruction. -/

public section
noncomputable section
open CategoryTheory TopologicalSpace TauCeti

namespace Smoothability
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι κ : Type}
  (U : ι → Opens X) (V : κ → Opens Y)
  (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ j, (V j : Set Y) = Set.univ)
  (f : C(X, Y)) (r : ι → κ) (hr : ∀ i, Set.MapsTo f (U i) (V (r i)))

/-- The ordinary mod-two singular image of a Čech class commutes with continuous pullbacks. -/
theorem cechToModTwoSingularCohomology_natural (n : ℕ)
    (c : CechContinuousCohomology (R := ℤ) (A := ZMod 2) (fun j => (V j : Set Y)) n) :
    cechToModTwoSingularCohomology U hU n
      (cechCoveredCohomologyMap (R := ℤ) (fun i => (U i : Set X))
        (fun j => (V j : Set Y)) f r hr n c) =
          singularModuleCohomologyMap (ZMod 2) n f
            (cechToModTwoSingularCohomology V hV n c) := by
  have h := ConcreteCategory.congr_hom
    (continuousCechToSingularCohomology_natural (X := TopCat.of X) (Y := TopCat.of Y)
      (R := ℤ) (A := ZMod 2) U V (TopCat.ofHom f) r hr hU hV n) c
  have h' := congrArg (integralChainsCoefficientCohomologyEquiv (ZMod 2) X n) h
  exact h'.trans (integralChainsCoefficientCohomologyEquiv_naturality (ZMod 2) f n _)

variable (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun j => (V j : Set Y))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun j => (V j : Set Y)) g)
  (l : CechContinuousCochain (fun j => (V j : Set Y)) (spinGroup (realCliffordForm n 0)) 1)
  (hl : ∀ (a : Fin 2 → κ) (x : cechOverlap (fun j => (V j : Set Y)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)

/-- The actual singular Spin obstruction commutes with maps of the actual covered spaces. -/
theorem spinSingularObstruction_natural :
    spinSingularObstruction U hU n
      (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set Y))
        f r hr 1 g)
      (IsCechOneCocycle.coveredPullback (fun i => (U i : Set X))
        (fun j => (V j : Set Y)) f r hr g hg)
      (cechCoveredPullback (fun i => (U i : Set X)) (fun j => (V j : Set Y))
        f r hr 1 l)
      (cechCoveredLift_rightHom (fun i => (U i : Set X)) (fun j => (V j : Set Y))
        f r hr _ g l hl) =
        singularModuleCohomologyMap (ZMod 2) 2 f
          (spinSingularObstruction V hV n g hg l hl) := by
  change cechToModTwoSingularCohomology U hU 2
    (cechLiftObstructionClass _ _ _ _ _ _ _ _) =
      singularModuleCohomologyMap (ZMod 2) 2 f
        (cechToModTwoSingularCohomology V hV 2
          (cechLiftObstructionClass _ _ _ _ _ _ _ _))
  exact (congrArg (cechToModTwoSingularCohomology U hU 2)
    (cechLiftObstructionClass_coveredPullback (fun i => (U i : Set X))
      (fun j => (V j : Set Y)) f r hr
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n) (realSpinKernel_isEmbedding n)
      (realSpinKernel_central n) g hg l hl)).trans
        (cechToModTwoSingularCohomology_natural U V hU hV f r hr 2 _)

end Smoothability
