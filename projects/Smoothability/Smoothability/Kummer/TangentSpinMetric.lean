/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TangentFrameTrivialization
public import Smoothability.LinearAlgebra.HermitianCoordinates

/-! # Metric and topological compatibility of the Kummer Spin coordinates -/

public section
noncomputable section
open Bundle Set TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)

/-- The actual Spin coordinates preserve the chosen positive Riemannian quadratic form. -/
theorem surfaceTangentSpinCoordinates_metric (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (v : TangentSpace IC x) :
    realCliffordForm 4 0 (surfaceTangentSpinCoordinates a x hx v) =
      surfaceTangentComplexInvariantMetric.inner x v v := by
  rw [← spinFourComplexCoordinates_normSq, surfaceTangentSpinCoordinates_complex,
    hermitianBasis_normSq (surfaceTangentHermitianCore x) _
      (surfaceTangentPositiveVolumeBasis_inner a x hx), surfaceTangentHermitianCore_re]

/-- The original metric tangent fibre is isometric to the actual Spin vector quadratic space. -/
@[expose] def surfaceTangentSpinIsometry (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    (surfaceTangentComplexInvariantMetric.inner x).toBilinForm.toQuadraticMap.IsometryEquiv
      (realCliffordForm 4 0) where
  toLinearEquiv := surfaceTangentSpinCoordinates a x hx
  map_app' := surfaceTangentSpinCoordinates_metric a x hx

/-- The isometry uses exactly the already constructed original tangent coordinates. -/
theorem surfaceTangentSpinIsometry_apply (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (v : TangentSpace IC x) :
    surfaceTangentSpinIsometry a x hx v = surfaceTangentSpinCoordinates a x hx v := rfl

/-- The original complex tangent bundle is locally a product in its real Spin coordinates. -/
@[expose] def surfaceTangentSpinFrameHomeomorph (a : Surface) :
    {p : TangentBundle IC Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet} ≃ₜ
    ↥((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) × (Fin 4 → ℝ) :=
  (surfaceTangentFrameHomeomorph a).trans
    (Homeomorph.prodCongr (Homeomorph.refl _)
      spinFourComplexCoordinatesContinuousLinearEquiv.symm.toHomeomorph)

/-- These topological Spin coordinates coincide with the actual fibrewise coordinates. -/
theorem surfaceTangentSpinFrameHomeomorph_coordinates (a : Surface)
    (p : {p : TangentBundle IC Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet}) :
    (surfaceTangentSpinFrameHomeomorph a p).2 =
      surfaceTangentSpinCoordinates a p.1.proj p.2 p.1.2 := by
  change spinFourComplexCoordinates.symm (surfaceTangentFrameCoordinates a p.1) = _
  rw [surfaceTangentFrameCoordinates_eq a p.1 p.2]
  rfl

/-- The topological Spin trivialization preserves the original base point. -/
theorem surfaceTangentSpinFrameHomeomorph_proj (a : Surface)
    (p : {p : TangentBundle IC Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet}) :
    ((surfaceTangentSpinFrameHomeomorph a p).1 : Surface) = p.1.proj := rfl

/-- The original real tangent bundle has the same genuine local Spin coordinate homeomorphism. -/
@[expose] def surfaceRealTangentSpinFrameHomeomorph (a : Surface) :
    {p : TangentBundle IR Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet} ≃ₜ
    ↥((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) × (Fin 4 → ℝ) :=
  ((complexTangentRealificationHomeomorph (M := Surface) (E := ℂ × ℂ)).symm.subtype
    (p := fun p => p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (q := fun p => p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (fun _ => Iff.rfl)).trans (surfaceTangentSpinFrameHomeomorph a)

/-- The real tangent local homeomorphism uses the actual real fibre coordinates. -/
theorem surfaceRealTangentSpinFrameHomeomorph_coordinates (a : Surface)
    (p : {p : TangentBundle IR Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet}) :
    (surfaceRealTangentSpinFrameHomeomorph a p).2 =
      surfaceRealTangentSpinCoordinates a p.1.proj p.2 p.1.2 := by
  exact surfaceTangentSpinFrameHomeomorph_coordinates a
    ⟨⟨p.1.proj, (complexTangentRealification p.1.proj).symm p.1.2⟩, p.2⟩

/-- The real tangent Spin trivialization preserves the original base point. -/
theorem surfaceRealTangentSpinFrameHomeomorph_proj (a : Surface)
    (p : {p : TangentBundle IR Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet}) :
    ((surfaceRealTangentSpinFrameHomeomorph a p).1 : Surface) = p.1.proj := rfl

end Smoothability.Kummer
