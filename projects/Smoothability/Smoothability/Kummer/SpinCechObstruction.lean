/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpinFrameProjection
public import Smoothability.Topology.SpinCechObstruction

/-! # The Čech Spin obstruction of the actual Kummer tangent transitions

The cover consists of the original tangent trivialization domains. The projected transition
functions act by the original tangent coordinate changes; their lifting obstruction is zero for
every continuous choice of lifts. Comparison with the singular Wu class remains a separate theorem.
-/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)
local notation "SOFour" => QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

/-- The original tangent trivialization domains, indexed by surface points. -/
@[expose] def surfaceTangentCechCover (a : Surface) : Set Surface :=
  (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet

/-- Every member of the actual tangent cover is open. -/
theorem surfaceTangentCechCover_isOpen (a : Surface) : IsOpen (surfaceTangentCechCover a) :=
  (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).open_baseSet

/-- The actual tangent trivializations cover the original surface. -/
theorem surfaceTangentCechCover_mem (x : Surface) : x ∈ surfaceTangentCechCover x :=
  mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) x

/-- The concrete Spin transitions regarded as continuous cochains on the original intersections. -/
@[expose] def surfaceTangentSpinCechTransition :
    CechContinuousCochain surfaceTangentCechCover SpinFour 1 :=
  fun a => ⟨fun x => surfaceTangentSpinTransition (a 0) (a 1) ⟨x.1, x.2 0, x.2 1⟩,
    (surfaceTangentSpinTransition_continuous (a 0) (a 1)).comp
      (continuous_subtype_val.subtype_mk _)⟩

/-- The actual Spin transitions satisfy the full Čech equation, including repeated indices. -/
theorem surfaceTangentSpinCechTransition_cocycle :
    IsCechOneCocycle surfaceTangentCechCover surfaceTangentSpinCechTransition := by
  intro a x
  exact surfaceTangentSpinTransition_mul (a 0) (a 1) (a 2) x.1 (x.2 0) (x.2 1) (x.2 2)

/-- The actual oriented metric tangent transitions, using the original
Spin vector representation. -/
@[expose] def surfaceTangentSOCechTransition :
    CechContinuousCochain surfaceTangentCechCover SOFour 1 :=
  fun a => ⟨fun x => CliffordAlgebra.realCliffordSpinProjectionZero 4
    (surfaceTangentSpinCechTransition a x),
      (CliffordAlgebra.realCliffordSpinProjectionZero 4).continuous.comp
        (surfaceTangentSpinCechTransition a).continuous⟩

/-- Projection in the original group extension gives these same tangent transitions. -/
theorem surfaceTangentSpinCechTransition_rightHom (a : Fin 2 → Surface)
    (x : cechOverlap surfaceTangentCechCover a) :
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom
      (surfaceTangentSpinCechTransition a x) = surfaceTangentSOCechTransition a x :=
  (CliffordAlgebra.realCliffordSpinProjectionZero_apply 4 _).symm

/-- The original SO transitions satisfy their exact triple-overlap equation. -/
theorem surfaceTangentSOCechTransition_cocycle :
    IsCechOneCocycle surfaceTangentCechCover surfaceTangentSOCechTransition := by
  intro a x
  have h := congrArg (CliffordAlgebra.realCliffordSpinProjectionZero 4)
    (surfaceTangentSpinCechTransition_cocycle a x)
  simpa only [surfaceTangentSOCechTransition, cechContinuousPullback,
    ContinuousMap.coe_mk, map_mul] using h

/-- The SO cochain acts on each original tangent vector by its actual change of coordinates. -/
theorem surfaceTangentSOCechTransition_coordinates (a : Fin 2 → Surface)
    (x : cechOverlap surfaceTangentCechCover a) (v : TangentSpace IC x.1) :
    ((surfaceTangentSOCechTransition a x : SOFour) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
      (surfaceTangentSpinCoordinates (a 0) x.1 (x.2 0) v) =
        surfaceTangentSpinCoordinates (a 1) x.1 (x.2 1) v :=
  surfaceTangentSpinTransition_projection (a 0) (a 1) x.1 (x.2 0) (x.2 1) v

/-- The actual fixed-cover Čech obstruction of the original oriented metric tangent bundle. -/
@[expose] def surfaceSpinCechObstruction :
    CechContinuousCohomology (R := ℤ) (A := ZMod 2) surfaceTangentCechCover 2 :=
  spinCechObstructionClass surfaceTangentCechCover 4 surfaceTangentSOCechTransition
    surfaceTangentSOCechTransition_cocycle surfaceTangentSpinCechTransition
      surfaceTangentSpinCechTransition_rightHom

/-- The actual Kummer tangent Spin lifting obstruction vanishes in
continuous Čech cohomology. -/
theorem surfaceSpinCechObstruction_eq_zero : surfaceSpinCechObstruction = 0 :=
  cechLiftObstructionClass_zero_of_cocycle _ _ _ _ _ _ _ _
    surfaceTangentSpinCechTransition_cocycle

/-- Every continuous choice of lifts of these original tangent transitions
gives zero obstruction. -/
theorem surfaceSpinCechObstruction_any_lifts_eq_zero
    (l : CechContinuousCochain surfaceTangentCechCover SpinFour 1)
    (hl : ∀ (a : Fin 2 → Surface) (x : cechOverlap surfaceTangentCechCover a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (l a x) =
        surfaceTangentSOCechTransition a x) :
    spinCechObstructionClass surfaceTangentCechCover 4 surfaceTangentSOCechTransition
      surfaceTangentSOCechTransition_cocycle l hl = 0 := by
  rw [spinCechObstructionClass_independent _ _ _ _ surfaceTangentSpinCechTransition
    surfaceTangentSpinCechTransition_rightHom l hl]
  exact surfaceSpinCechObstruction_eq_zero

end Smoothability.Kummer
