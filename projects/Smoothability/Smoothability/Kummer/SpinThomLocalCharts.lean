/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Kummer.SpinThomMap
public import Smoothability.Topology.BaseChartRestriction
public import Smoothability.Topology.SpinFourFrameProduct
/-! # Actual local product coordinates for Kummer Spin-frame evaluation. -/
public section
noncomputable section
open Bundle CategoryTheory Set TauCeti
open scoped Manifold
namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)
local notation "S" => surfaceSpinBundleCore.TotalSpace
local notation "G" => spinGroup (realCliffordForm 4 0)
local notation "V" => Fin 4 → ℝ
local notation "TM" => TangentBundle IR Surface
variable (a : Surface) (U : Set Surface)
  (hU : U ⊆ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)

/-- Restriction of the actual Spin-bundle chart to any subset of its base. -/
@[expose] def surfaceSpinRestrictedHomeomorph :
    {p : S // p.proj ∈ U} ≃ₜ U × G :=
  (surfaceSpinBundleCore.localTriv a).preimageHomeomorph (by
    rw [← surfaceSpinBundleCore.baseSet_at, surfaceSpinBundleCore_baseSet]
    exact hU)

/-- The restricted original Spin chart retains its base and actual local Spin coordinate. -/
theorem surfaceSpinRestrictedHomeomorph_apply (p : {p : S // p.proj ∈ U}) :
    surfaceSpinRestrictedHomeomorph a U hU p =
      (⟨p.val.proj, p.property⟩, (surfaceSpinBundleCore.localTriv a p.val).2) :=
  Trivialization.preimageHomeomorph_apply _ _ _

/-- Restriction of the actual real tangent Spin-coordinate homeomorphism. -/
@[expose] def surfaceTangentSpinRestrictedHomeomorph :
    {p : TM // p.proj ∈ U} ≃ₜ U × V :=
  baseChartRestrictionHomeomorph (π (ℂ × ℂ) (TangentSpace IR : Surface → Type))
    (FiberBundle.continuous_proj (ℂ × ℂ) (TangentSpace IR))
    (surfaceRealTangentSpinFrameHomeomorph a)
    (surfaceRealTangentSpinFrameHomeomorph_proj a) U hU

theorem surfaceTangentSpinRestrictedHomeomorph_apply (p : {p : TM // p.proj ∈ U}) :
    surfaceTangentSpinRestrictedHomeomorph a U hU p =
      (⟨p.val.proj, p.property⟩,
        surfaceRealTangentSpinCoordinates a p.val.proj (hU p.property) p.val.2) := by
  rw [surfaceTangentSpinRestrictedHomeomorph, baseChartRestrictionHomeomorph_apply,
    surfaceRealTangentSpinFrameHomeomorph_coordinates]

/-- The actual real Spin frame has the original local Clifford-action coordinate. -/
theorem surfaceRealSpinFrame_coordinates (p : S)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (v : V) :
    surfaceRealTangentSpinCoordinates a p.proj hp (surfaceRealSpinFrame p v) =
      (surfaceSpinBundleCore.localTriv a p).2 • v := by
  change surfaceTangentSpinCoordinates a p.proj hp
    ((complexTangentRealification p.proj).symm
      (complexTangentRealification p.proj
        (surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p) v))) = _
  erw [ContinuousLinearEquiv.symm_apply_apply]
  exact surfaceSpinBundleFrame_coordinates a p hp v

/-- Source coordinates absorb the actual frame action, making evaluation a projection. -/
@[expose] def surfaceSpinFrameRestrictedHomeomorph :
    {p : S × V // p.1.proj ∈ U} ≃ₜ G × (U × V) :=
  (prodPreimageHomeomorph (fun p : S => p.proj) U).trans
    (((surfaceSpinRestrictedHomeomorph a U hU).prodCongr (Homeomorph.refl V)).trans
      (spinFourFrameProductHomeomorph U))

theorem surfaceSpinFrameRestrictedHomeomorph_apply
    (p : {p : S × V // p.1.proj ∈ U}) :
    surfaceSpinFrameRestrictedHomeomorph a U hU p =
      ((surfaceSpinBundleCore.localTriv a p.val.1).2,
        (⟨p.val.1.proj, p.property⟩, (surfaceSpinBundleCore.localTriv a p.val.1).2 • p.val.2)) := by
  change spinFourFrameProductHomeomorph U
    (surfaceSpinRestrictedHomeomorph a U hU ⟨p.val.1, p.property⟩, p.val.2) = _
  rw [surfaceSpinRestrictedHomeomorph_apply]
  rfl

/-- This is the local commutative square for the original frame-evaluation map. -/
theorem surfaceSpinFrameMap_local_coordinates
    (p : {p : S × V // p.1.proj ∈ U}) :
    surfaceTangentSpinRestrictedHomeomorph a U hU
      ⟨surfaceSpinFrameMap p.val, p.property⟩ =
        (surfaceSpinFrameRestrictedHomeomorph a U hU p).2 := by
  rw [surfaceTangentSpinRestrictedHomeomorph_apply,
    surfaceSpinFrameRestrictedHomeomorph_apply]
  apply Prod.ext
  · rfl
  · exact surfaceRealSpinFrame_coordinates a p.val.1 (hU p.property) p.val.2

/-- Original zero vectors are exactly the zero vectors in these tangent coordinates. -/
theorem surfaceTangentSpinRestrictedHomeomorph_nonzero
    (p : {p : TM // p.proj ∈ U}) :
    (surfaceTangentSpinRestrictedHomeomorph a U hU p).2 ≠ 0 ↔ p.val.2 ≠ 0 := by
  rw [surfaceTangentSpinRestrictedHomeomorph_apply]
  exact (surfaceRealTangentSpinCoordinates a p.val.proj (hU p.property)).map_ne_zero_iff

/-- Original source nonzero vectors remain nonzero after the frame-action coordinates. -/
theorem surfaceSpinFrameRestrictedHomeomorph_nonzero
    (p : {p : S × V // p.1.proj ∈ U}) :
    (surfaceSpinFrameRestrictedHomeomorph a U hU p).2.2 ≠ 0 ↔ p.val.2 ≠ 0 := by
  change (spinFourFrameProductHomeomorph U
    (surfaceSpinRestrictedHomeomorph a U hU ⟨p.val.1, p.property⟩, p.val.2)).2.2 ≠ 0 ↔ _
  exact spinFourFrameProductHomeomorph_nonzero U _
end Smoothability.Kummer
