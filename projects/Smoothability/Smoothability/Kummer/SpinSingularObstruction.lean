/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpinCechObstruction
public import Smoothability.Topology.SpinSingularObstruction

/-! # Vanishing of the actual singular Kummer Spin obstruction

This uses the actual tangent transitions, their original chart domains, the actual Spin kernel,
and the canonical comparison through the Čech–singular total complex. The equality with
the independently defined `surfaceWuTwo` is proved in the later `SpinWuComparison` module.
-/

public section
noncomputable section
open TopologicalSpace TauCeti

namespace Smoothability.Kummer

/-- The original tangent chart cover, bundled as actual open subsets of the original surface. -/
@[expose] def surfaceTangentOpenCover (a : Surface) : Opens Surface :=
  ⟨surfaceTangentCechCover a, surfaceTangentCechCover_isOpen a⟩

/-- These actual open tangent chart domains cover the entire original Kummer surface. -/
theorem surfaceTangentOpenCover_covers :
    ⋃ a, (surfaceTangentOpenCover a : Set Surface) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨x, surfaceTangentCechCover_mem x⟩

/-- The actual singular mod-two image of the tangent Spin lifting obstruction. -/
@[expose] def surfaceSpinSingularObstruction : singularModuleCohomology (ZMod 2) 2 Surface :=
  spinSingularObstruction surfaceTangentOpenCover surfaceTangentOpenCover_covers 4
    surfaceTangentSOCechTransition surfaceTangentSOCechTransition_cocycle
      surfaceTangentSpinCechTransition surfaceTangentSpinCechTransition_rightHom

/-- The original tangent Spin obstruction vanishes in actual mod-two singular cohomology. -/
theorem surfaceSpinSingularObstruction_eq_zero : surfaceSpinSingularObstruction = 0 :=
  spinSingularObstruction_eq_zero_of_cocycle surfaceTangentOpenCover
    surfaceTangentOpenCover_covers 4 surfaceTangentSOCechTransition
      surfaceTangentSOCechTransition_cocycle surfaceTangentSpinCechTransition
        surfaceTangentSpinCechTransition_rightHom surfaceTangentSpinCechTransition_cocycle

/-- Every continuous choice of Spin lifts gives this same zero singular obstruction class. -/
theorem surfaceSpinSingularObstruction_any_lifts_eq_zero
    (l : CechContinuousCochain surfaceTangentCechCover (spinGroup (realCliffordForm 4 0)) 1)
    (hl : ∀ (a : Fin 2 → Surface) (x : cechOverlap surfaceTangentCechCover a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (l a x) =
        surfaceTangentSOCechTransition a x) :
    spinSingularObstruction surfaceTangentOpenCover surfaceTangentOpenCover_covers 4
      surfaceTangentSOCechTransition surfaceTangentSOCechTransition_cocycle l hl = 0 := by
  exact (congrArg (cechToModTwoSingularCohomology surfaceTangentOpenCover
    surfaceTangentOpenCover_covers 2)
      (surfaceSpinCechObstruction_any_lifts_eq_zero l hl)).trans (map_zero _)

end Smoothability.Kummer
