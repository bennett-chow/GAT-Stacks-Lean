/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinCechObstruction
public import Smoothability.Topology.CechSingularComparison
public import Smoothability.Topology.IntegralChainsCoefficientCohomology

/-! # The actual singular class of a continuous Spin lifting obstruction

The class is the canonical Čech-to-singular image of the genuine Spin defect, followed by the
existing comparison of integral-chain cohomology with ordinary mod-two singular cohomology.
Its identification with the tangent cohomological Wu class is a separate geometric obligation.
-/

public section
noncomputable section
open CategoryTheory TopologicalSpace TauCeti

namespace Smoothability
variable {X : Type} [TopologicalSpace X] {ι : Type}
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)

/-- The canonical comparison of continuous two-element Čech cohomology with the original
ordinary mod-two singular cohomology, preserving the actual singular simplex coefficients. -/
@[expose] def cechToModTwoSingularCohomology (n : ℕ) :
    CechContinuousCohomology (R := ℤ) (A := ZMod 2) (fun i => (U i : Set X)) n →+
      singularModuleCohomology (ZMod 2) n X :=
  (integralChainsCoefficientCohomologyEquiv (ZMod 2) X n).toAddMonoidHom.comp
    (continuousCechToSingularCohomology (X := TopCat.of X)
      (R := ℤ) (A := ZMod 2) U hU n).hom.toAddMonoidHom

variable (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (l : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)

/-- The singular Spin obstruction of the specified actual transition functions and open cover. -/
@[expose] def spinSingularObstruction : singularModuleCohomology (ZMod 2) 2 X :=
  cechToModTwoSingularCohomology U hU 2
    (spinCechObstructionClass (fun i => (U i : Set X)) n g hg l hl)

/-- The actual singular obstruction is independent of the chosen continuous lifts. -/
theorem spinSingularObstruction_independent
    (l' : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
    (hl' : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l' a x) = g a x) :
    spinSingularObstruction U hU n g hg l' hl' = spinSingularObstruction U hU n g hg l hl := by
  apply congrArg (cechToModTwoSingularCohomology U hU 2)
  exact spinCechObstructionClass_independent _ n g hg l hl l' hl'

/-- A genuine continuous Spin cocycle lift has zero class in the original mod-two singular
cohomology, using the actual Čech–singular comparison. -/
theorem spinSingularObstruction_eq_zero_of_cocycle
    (h : IsCechOneCocycle (fun i => (U i : Set X)) l) :
    spinSingularObstruction U hU n g hg l hl = 0 := by
  change cechToModTwoSingularCohomology U hU 2
    (cechLiftObstructionClass _ _ _ _ _ _ _ _) = 0
  rw [cechLiftObstructionClass_zero_of_cocycle _ _ _ _ _ _ _ _ h, map_zero]

end Smoothability
