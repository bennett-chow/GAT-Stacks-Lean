/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpecialLinearCocycle
public import Smoothability.Topology.ComplexRealification

/-! # The actual real Kummer tangent cocycle

The original complex tangent operators are restricted to real scalars, without replacing
any fibre topology. A cover is still an explicit input to the final lifting theorem.
-/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff MatrixGroups

namespace Smoothability.Kummer

/-- The real matrix of the actual volume-normalized tangent transition. -/
@[expose] def surfaceRealTangentTransition (a b : Surface)
    (x : ↥(tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b)) : SL(4, ℝ) :=
  complexPairRealRepresentation (surfaceSpecialLinearTransition a b x)

/-- Recovering the real operator gives the original tangent operator with scalars restricted. -/
theorem surfaceRealTangentTransition_toLin (a b : Surface)
    (x : ↥(tangentVolumeFrameDomain a ∩ tangentVolumeFrameDomain b)) :
    Matrix.toLin complexPairRealBasis complexPairRealBasis
      (surfaceRealTangentTransition a b x : Matrix (Fin 4) (Fin 4) ℝ) =
      (surfaceVolumeTransition a b x).toLinearMap.restrictScalars ℝ := by
  change Matrix.toLin complexPairRealBasis complexPairRealBasis
    (complexSpecialLinearRealification (Module.Basis.finTwoProd ℂ) complexPairRealBasis
      (surfaceSpecialLinearTransition a b x) : Matrix (Fin 4) (Fin 4) ℝ) = _
  rw [complexSpecialLinearRealification_toLin, surfaceSpecialLinearTransition_toLin]

/-- The actual real tangent transition is continuous on its original overlap. -/
theorem continuous_surfaceRealTangentTransition (a b : Surface) :
    Continuous (surfaceRealTangentTransition a b) :=
  complexPairRealRepresentation.continuous.comp (continuous_surfaceSpecialLinearTransition a b)

/-- Each actual real tangent chart has identity self-transition. -/
theorem surfaceRealTangentTransition_self (a x : Surface)
    (hx : x ∈ tangentVolumeFrameDomain a) :
    surfaceRealTangentTransition a a ⟨x, hx, hx⟩ = 1 := by
  unfold surfaceRealTangentTransition
  rw [surfaceSpecialLinearTransition_self a x hx, map_one]

/-- The original real tangent transitions satisfy the cocycle law. -/
theorem surfaceRealTangentTransition_mul (a b c x : Surface)
    (ha : x ∈ tangentVolumeFrameDomain a) (hb : x ∈ tangentVolumeFrameDomain b)
    (hc : x ∈ tangentVolumeFrameDomain c) :
    surfaceRealTangentTransition b c ⟨x, hb, hc⟩ *
      surfaceRealTangentTransition a b ⟨x, ha, hb⟩ =
      surfaceRealTangentTransition a c ⟨x, ha, hc⟩ := by
  unfold surfaceRealTangentTransition
  rw [← map_mul complexPairRealRepresentation, surfaceSpecialLinearTransition_mul a b c x ha hb hc]

/-- Every specified covering homomorphism of the real special linear group lifts the actual
real tangent cocycle. No unrelated representation is an input. -/
theorem surfaceRealTangentTransition_coveringLift
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →ₜ* SL(4, ℝ)) (hp : IsCoveringMap p) :
    ∃ F : SL(2, ℂ) →ₜ* E,
      (∀ a b x, p (F (surfaceSpecialLinearTransition a b x)) =
        surfaceRealTangentTransition a b x) ∧
      (∀ a b : Surface, Continuous (fun x => F (surfaceSpecialLinearTransition a b x))) ∧
      (∀ a b c x : Surface, ∀ (ha : x ∈ tangentVolumeFrameDomain a)
        (hb : x ∈ tangentVolumeFrameDomain b) (hc : x ∈ tangentVolumeFrameDomain c),
        F (surfaceSpecialLinearTransition b c ⟨x, hb, hc⟩) *
          F (surfaceSpecialLinearTransition a b ⟨x, ha, hb⟩) =
          F (surfaceSpecialLinearTransition a c ⟨x, ha, hc⟩)) := by
  obtain ⟨F, hF, hcont, hmul⟩ :=
    surfaceSpecialLinearTransition_coveringLift p hp complexPairRealRepresentation
  exact ⟨F, fun a b x => DFunLike.congr_fun hF (surfaceSpecialLinearTransition a b x), hcont, hmul⟩

end Smoothability.Kummer
