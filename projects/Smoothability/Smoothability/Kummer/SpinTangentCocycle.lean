/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.UnitaryTangentCocycle
public import Smoothability.Topology.SpinFourComplexRepresentation

/-! # A Spin(4) lift of the actual Kummer tangent transitions

The continuous lift is defined on every original chart overlap. Its projection has exactly
our positive-volume orthonormal tangent coordinates, on both the original complex tangent
bundle with restricted scalars and the original real tangent bundle.
-/

public section
noncomputable section
open Bundle Set TauCeti
open scoped Manifold Matrix

namespace Smoothability.Kummer

local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)

/-- The actual tangent cocycle lifted into the original Clifford Spin(4) group. -/
@[expose] def surfaceTangentSpinTransition (a b : Surface)
    (x : ↥((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet ∩
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)) :
    spinGroup (realCliffordForm 4 0) :=
  specialUnitaryToSpinFour (surfaceTangentSpecialUnitaryTransition a b x)

/-- The actual Spin-valued tangent transition is continuous on its original overlap. -/
theorem surfaceTangentSpinTransition_continuous (a b : Surface) :
    Continuous (surfaceTangentSpinTransition a b) :=
  specialUnitaryToSpinFour.continuous.comp (surfaceTangentSpecialUnitaryTransition_continuous a b)

/-- The lifted transitions obey the group cocycle equation on every triple overlap. -/
theorem surfaceTangentSpinTransition_mul (a b c x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)
    (hc : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) c).baseSet) :
    surfaceTangentSpinTransition b c ⟨x, hb, hc⟩ *
      surfaceTangentSpinTransition a b ⟨x, ha, hb⟩ =
        surfaceTangentSpinTransition a c ⟨x, ha, hc⟩ := by
  unfold surfaceTangentSpinTransition
  rw [← map_mul, surfaceTangentSpecialUnitaryTransition_mul a b c x ha hb hc]

/-- Self-transitions lift to the group identity. -/
theorem surfaceTangentSpinTransition_self (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceTangentSpinTransition a a ⟨x, hx, hx⟩ = 1 := by
  unfold surfaceTangentSpinTransition
  rw [surfaceTangentSpecialUnitaryTransition_self a x hx, map_one]

/-- Reversing an actual lifted transition gives its inverse. -/
theorem surfaceTangentSpinTransition_reverse (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) :
    surfaceTangentSpinTransition b a ⟨x, hb, ha⟩ =
      (surfaceTangentSpinTransition a b ⟨x, ha, hb⟩)⁻¹ := by
  unfold surfaceTangentSpinTransition
  rw [surfaceTangentSpecialUnitaryTransition_reverse a b x ha hb, map_inv]

/-- Coordinates of the original tangent fibre in the actual real Spin vector representation. -/
@[expose] def surfaceTangentSpinCoordinates (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    TangentSpace IC x ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  ((surfaceTangentPositiveVolumeBasis a x hx).equivFun.restrictScalars ℝ).trans
    spinFourComplexCoordinates.symm

/-- Complex coordinates recover exactly the actual tangent-basis coefficients. -/
theorem surfaceTangentSpinCoordinates_complex (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (v : TangentSpace IC x) :
    spinFourComplexCoordinates (surfaceTangentSpinCoordinates a x hx v) =
      (surfaceTangentPositiveVolumeBasis a x hx).repr v := by
  simp only [surfaceTangentSpinCoordinates, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]

/-- The lifted Clifford action is the actual change between tangent-fibre coordinates. -/
theorem surfaceTangentSpinTransition_action (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)
    (v : TangentSpace IC x) :
    surfaceTangentSpinTransition a b ⟨x, ha, hb⟩ • surfaceTangentSpinCoordinates a x ha v =
      surfaceTangentSpinCoordinates b x hb v := by
  apply spinFourComplexCoordinates.injective
  rw [surfaceTangentSpinTransition, specialUnitaryToSpinFour_complex_action,
    surfaceTangentSpinCoordinates_complex, surfaceTangentSpinCoordinates_complex,
    surfaceTangentSpecialUnitaryTransition_coe]
  exact surfaceTangentUnitaryTransition_mulVec_repr a b x ha hb v

/-- Projection through the actual Spin double cover gives the original tangent coordinate change. -/
theorem surfaceTangentSpinTransition_projection (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)
    (v : TangentSpace IC x) :
    ((CliffordAlgebra.realCliffordSpinProjectionZero 4
      (surfaceTangentSpinTransition a b ⟨x, ha, hb⟩) :
        TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)) :
          (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (surfaceTangentSpinCoordinates a x ha v) =
      surfaceTangentSpinCoordinates b x hb v := by
  rw [spinFourProjection_apply, surfaceTangentSpinTransition_action a b x ha hb]

/-- The same real coordinates on the real tangent bundle of the original restricted atlas. -/
@[expose] def surfaceRealTangentSpinCoordinates (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    TangentSpace IR x ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  (complexTangentRealification x).symm.toLinearEquiv.trans
    (surfaceTangentSpinCoordinates a x hx)

/-- The projected Spin cocycle acts on the original real tangent bundle as its coordinate change. -/
theorem surfaceRealTangentSpinTransition_projection (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)
    (v : TangentSpace IR x) :
    ((CliffordAlgebra.realCliffordSpinProjectionZero 4
      (surfaceTangentSpinTransition a b ⟨x, ha, hb⟩) :
        TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)) :
          (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (surfaceRealTangentSpinCoordinates a x ha v) =
      surfaceRealTangentSpinCoordinates b x hb v :=
  surfaceTangentSpinTransition_projection a b x ha hb ((complexTangentRealification x).symm v)

end Smoothability.Kummer
