/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinSingularObstruction
public import Smoothability.Topology.CechDegreeTwoInjective
public import Smoothability.Topology.ModuleCohomologyHomotopy

/-! # The actual singular Spin obstruction detects continuous lifted cocycles

The cover members have vanishing ordinary mod-two first cohomology, and the original base is
locally path connected. Given actual continuous lifts on all double overlaps, vanishing of the
singular class is equivalent to the existence of continuous lifts satisfying the cocycle law.
-/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace TauCeti

namespace Smoothability
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {ι : Type}
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ)

/-- If every original cover member has zero first mod-two cohomology, the canonical ordinary
mod-two Čech-to-singular comparison is injective in degree two. -/
theorem cechToModTwoSingularCohomology_two_injective
    (hH : ∀ i, IsZero (singularModuleCohomology (ZMod 2) 1 (U i))) :
    Function.Injective (cechToModTwoSingularCohomology U hU 2) := by
  have hz (i : ι) : IsZero (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (ZMod 2)) (TopCat.of (U i)) 1) := by
    have : Subsingleton (singularModuleCohomology (ZMod 2) 1 (U i)) :=
      ModuleCat.subsingleton_of_isZero (hH i)
    have : Subsingleton (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ (ZMod 2)) (TopCat.of (U i)) 1) :=
      ⟨fun x y => (integralChainsCoefficientCohomologyEquiv (ZMod 2) (U i) 1).injective
        (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact (integralChainsCoefficientCohomologyEquiv (ZMod 2) X 2).injective.comp
    (continuousCechToSingularCohomology_two_injective_of_cover (X := TopCat.of X)
      (R := ℤ) (A := ZMod 2) U hU hz)

variable (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (l : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)

/-- The actual singular Spin obstruction vanishes exactly when the original SO transitions
admit a genuine continuous Spin cocycle lift on these same overlaps. -/
theorem spinSingularObstruction_eq_zero_iff
    (hH : ∀ i, IsZero (singularModuleCohomology (ZMod 2) 1 (U i))) :
    spinSingularObstruction U hU n g hg l hl = 0 ↔
      ∃ m : CechContinuousCochain (fun i => (U i : Set X))
          (spinGroup (realCliffordForm n 0)) 1,
        (∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
          (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a x) = g a x) ∧
            IsCechOneCocycle (fun i => (U i : Set X)) m := by
  change cechToModTwoSingularCohomology U hU 2
    (spinCechObstructionClass _ n g hg l hl) = 0 ↔ _
  rw [map_eq_zero_iff _ (cechToModTwoSingularCohomology_two_injective U hU hH)]
  exact spinCechObstructionClass_eq_zero_iff _ n g hg l hl

/-- Contractible original chart domains imply the needed vanishing hypothesis. Only the cover
members, and not their higher intersections, are required to be contractible here. -/
theorem spinSingularObstruction_eq_zero_iff_of_contractible
    [∀ i, ContractibleSpace (U i)] :
    spinSingularObstruction U hU n g hg l hl = 0 ↔
      ∃ m : CechContinuousCochain (fun i => (U i : Set X))
          (spinGroup (realCliffordForm n 0)) 1,
        (∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
          (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a x) = g a x) ∧
            IsCechOneCocycle (fun i => (U i : Set X)) m :=
  spinSingularObstruction_eq_zero_iff U hU n g hg l hl
    (fun _ => isZero_singularModuleCohomology_contractible (ZMod 2) 1 (by decide))

end Smoothability
