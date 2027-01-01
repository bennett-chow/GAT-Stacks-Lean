/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CentralExtensionCechGauge
public import Smoothability.Topology.SpinTransitionObstruction
import Mathlib.Data.Fin.Basic

/-! # Local-frame independence of the actual singular Spin obstruction -/

public section
noncomputable section
open TopologicalSpace TauCeti

namespace Smoothability
variable {X : Type} [TopologicalSpace X] {ι : Type}
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (l : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
  (hl : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)
  (b : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 0)
  (k : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 0)
  (hk : ∀ (a : Fin 1 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (k a x) = b a x)

/-- Lifted changes of local frames preserve the actual ordinary singular Spin obstruction. -/
theorem spinSingularObstruction_gaugeTransform :
    spinSingularObstruction U hU n (cechGaugeTransform (fun i => (U i : Set X)) b g)
      (hg.gaugeTransform _ b g) (cechGaugeTransform (fun i => (U i : Set X)) k l)
      (cechGaugeTransform_rightHom _ _ g l hl b k hk) =
        spinSingularObstruction U hU n g hg l hl := by
  apply congrArg (cechToModTwoSingularCohomology U hU 2)
  exact cechLiftObstructionClass_gaugeTransform _ _ (realSpinKernel_isEmbedding n)
    (realSpinKernel_central n) g hg l hl b k hk

omit [NeZero n] in
private def zeroOverlapToRepeated (a : Fin 1 → ι) :
    cechOverlap (fun i => (U i : Set X)) a ≃ₜ
      cechOverlap (fun i => (U i : Set X)) (fun _ : Fin 2 => a 0) where
  toFun x := ⟨x.1, fun _ => x.2 0⟩
  invFun x := ⟨x.1, fun i => by
    have hi : i = 0 := Fin.eq_zero i
    simpa only [hi] using x.2 0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [LocallyPathConnectedSpace X]
  (hsc : ∀ a : Fin 2 → ι, Nonempty (cechOverlap (fun i => (U i : Set X)) a) →
    SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a))

/-- On the stated simply connected intersections, every continuous change of the original SO
frames preserves the singular obstruction. Its local Spin lifts are constructed internally. -/
theorem spinTransitionObstruction_gaugeTransform :
    spinTransitionObstruction U hU n (cechGaugeTransform (fun i => (U i : Set X)) b g)
      (hg.gaugeTransform _ b g) hsc = spinTransitionObstruction U hU n g hg hsc := by
  have hz (a : Fin 1 → ι) (ha : Nonempty (cechOverlap (fun i => (U i : Set X)) a)) :
      SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a) := by
    have := hsc (fun _ => a 0) (ha.map (zeroOverlapToRepeated U a))
    exact (zeroOverlapToRepeated U a).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨k, hk⟩ := exists_cechCoveringLifts_of_simplyConnected U _
    (CliffordAlgebra.isCoveringMap_realCliffordSpinDoubleCoverZero_rightHom n)
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom_surjective 0 b hz
  obtain ⟨l, hl⟩ := exists_spinCechLifts_of_simplyConnected U n g hsc
  rw [spinTransitionObstruction_eq_of_lifts U hU n g hg hsc l hl,
    spinTransitionObstruction_eq_of_lifts U hU n _ _ hsc
      (cechGaugeTransform (fun i => (U i : Set X)) k l)
      (cechGaugeTransform_rightHom _ _ g l hl b k hk)]
  exact spinSingularObstruction_gaugeTransform U hU n g hg l hl b k hk

end Smoothability
