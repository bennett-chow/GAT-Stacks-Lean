/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpinFrameContinuity
public import Smoothability.LinearAlgebra.OrientedIsometry

/-! # All oriented metric tangent frames of the actual Kummer surface

The orientation is transported from the standard real vector space by the constructed local
metric frames. Every original chart gives the same orientation, and the projected SO(4) bundle
parametrizes all isometries in that component, not only a selected family of frames.
-/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "SOFour" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
local notation "o₀" => Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))

/-- The actual tangent orientation determined by the positive-volume metric frames. -/
@[expose] def surfaceTangentFrameOrientation (x : Surface) :
    Orientation ℝ (TangentSpace IC x) (Fin 4) :=
  Orientation.map (Fin 4)
    (surfaceTangentSpinIsometry x x
      (mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) x)).symm.toLinearEquiv o₀

/-- Every original local Spin coordinate map preserves the specified tangent orientation. -/
theorem surfaceTangentSpinCoordinates_orientation (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    Orientation.map (Fin 4) (surfaceTangentSpinCoordinates a x hx)
      (surfaceTangentFrameOrientation x) = o₀ := by
  let hxx := mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) x
  let g : SOFour := CliffordAlgebra.realCliffordSpinProjectionZero 4
    (surfaceTangentSpinTransition x a ⟨x, hxx, hx⟩)
  have he : surfaceTangentSpinCoordinates a x hx =
      (surfaceTangentSpinCoordinates x x hxx).trans (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) := by
    apply LinearEquiv.ext
    intro v
    exact (surfaceTangentSpinTransition_projection x a x hxx hx v).symm
  rw [he, Orientation.map_trans]
  have hb : Orientation.map (Fin 4) (surfaceTangentSpinCoordinates x x hxx)
      (surfaceTangentFrameOrientation x) = o₀ := by
    unfold surfaceTangentFrameOrientation
    change Orientation.map (Fin 4) (surfaceTangentSpinCoordinates x x hxx)
      (Orientation.map (Fin 4) (surfaceTangentSpinCoordinates x x hxx).symm o₀) = o₀
    rw [← Orientation.map_symm, Equiv.apply_symm_apply]
  rw [hb]
  exact specialOrthogonalGroup_preserves_orientation g o₀ (by simp)

/-- Each local inverse frame gives the same orientation on the original tangent fibre. -/
theorem surfaceTangentSpinIsometry_symm_orientation (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    Orientation.map (Fin 4) (surfaceTangentSpinIsometry a x hx).symm.toLinearEquiv o₀ =
      surfaceTangentFrameOrientation x := by
  change Orientation.map (Fin 4) (surfaceTangentSpinCoordinates a x hx).symm o₀ = _
  rw [← Orientation.map_symm, Equiv.symm_apply_eq]
  exact (surfaceTangentSpinCoordinates_orientation a x hx).symm

/-- The SO(4) fibre consists of all isometric tangent frames of the specified orientation. -/
@[expose] def surfaceOrientedFrameFiberEquiv (x : Surface) :
    SOFour ≃ {f : (realCliffordForm 4 0).IsometryEquiv
      (surfaceTangentComplexInvariantMetric.inner x).toBilinForm.toQuadraticMap //
        Orientation.map (Fin 4) f.toLinearEquiv o₀ = surfaceTangentFrameOrientation x} :=
  specialOrthogonalGroupEquivOrientedIsometry (nondegenerate_realCliffordForm 4 0)
    (surfaceTangentSpinIsometry x x
      (mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) x)).symm o₀ (by simp)

/-- The intrinsic parametrization is precisely the existing projected bundle frame. -/
theorem surfaceOrientedFrameFiberEquiv_apply (x : Surface) (g : SOFour) :
    (surfaceOrientedFrameFiberEquiv x g).1 =
      surfaceOrthogonalBundleFrame (⟨x, g⟩ : surfaceSpecialOrthogonalBundleCore.TotalSpace) := by
  apply DFunLike.ext
  intro v
  rfl

/-- Every actual projected bundle frame has the specified intrinsic tangent orientation. -/
theorem surfaceOrthogonalBundleFrame_orientation
    (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) :
    Orientation.map (Fin 4) (surfaceOrthogonalBundleFrame p).toLinearEquiv o₀ =
      surfaceTangentFrameOrientation p.proj := by
  have h := (surfaceOrientedFrameFiberEquiv p.proj (id (α := SOFour) p.2)).2
  rw [surfaceOrientedFrameFiberEquiv_apply] at h
  exact h

/-- Every isometric tangent frame in the specified orientation occurs in the actual SO(4) fibre,
with a unique group coordinate. -/
theorem surfaceOrthogonalBundleFrame_existsUnique (x : Surface)
    (f : (realCliffordForm 4 0).IsometryEquiv
      (surfaceTangentComplexInvariantMetric.inner x).toBilinForm.toQuadraticMap)
    (hf : Orientation.map (Fin 4) f.toLinearEquiv o₀ = surfaceTangentFrameOrientation x) :
    ∃! g : SOFour,
      surfaceOrthogonalBundleFrame
        (⟨x, g⟩ : surfaceSpecialOrthogonalBundleCore.TotalSpace) = f := by
  let y := (surfaceOrientedFrameFiberEquiv x).symm ⟨f, hf⟩
  have hy := congrArg Subtype.val ((surfaceOrientedFrameFiberEquiv x).apply_symm_apply ⟨f, hf⟩)
  rw [surfaceOrientedFrameFiberEquiv_apply] at hy
  refine ⟨y, hy, ?_⟩
  intro g hg
  apply (surfaceOrientedFrameFiberEquiv x).injective
  apply Subtype.ext
  rw [surfaceOrientedFrameFiberEquiv_apply, surfaceOrientedFrameFiberEquiv_apply]
  exact hg.trans hy.symm

end Smoothability.Kummer
