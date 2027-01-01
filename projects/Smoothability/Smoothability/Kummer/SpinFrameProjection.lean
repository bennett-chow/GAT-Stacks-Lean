/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.OrientedFrameTopology

/-! # The concrete Spin double cover of all intrinsic Kummer tangent frames -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)

/-- The actual Spin bundle maps continuously to all intrinsic oriented metric tangent frames. -/
@[expose] def surfaceSpinFrameProjection :
    C(surfaceSpinBundleCore.TotalSpace, SurfaceOrientedMetricFrame) :=
  ⟨fun p => surfaceOrientedFrameHomeomorph (surfaceSpinBundleProjection p),
    surfaceOrientedFrameHomeomorph.continuous.comp surfaceSpinBundleProjection.continuous⟩

/-- The Spin frame projection lies over the original surface point. -/
theorem surfaceSpinFrameProjection_proj (p : surfaceSpinBundleCore.TotalSpace) :
    (surfaceSpinFrameProjection p).proj = p.proj :=
  surfaceSpinBundleProjection_proj p

/-- Its tangent isometry is exactly the previously constructed Clifford frame. -/
theorem surfaceSpinFrameProjection_frame (p : surfaceSpinBundleCore.TotalSpace) :
    (surfaceSpinFrameProjection p).frame =
      surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p) := rfl

/-- The map to the full intrinsic oriented frame space is a genuine covering map. -/
theorem surfaceSpinFrameProjection_isCoveringMap : IsCoveringMap surfaceSpinFrameProjection :=
  surfaceSpinBundleProjection_isCoveringMap.homeomorph_comp surfaceOrientedFrameHomeomorph

/-- Every intrinsic oriented metric tangent frame has a Spin lift. -/
theorem surfaceSpinFrameProjection_surjective : Function.Surjective surfaceSpinFrameProjection :=
  surfaceOrientedFrameHomeomorph.surjective.comp surfaceSpinBundleProjection_surjective

/-- Every intrinsic frame has exactly two Spin lifts. -/
theorem surfaceSpinFrameProjection_card_fiber (f : SurfaceOrientedMetricFrame) :
    Nat.card {p : surfaceSpinBundleCore.TotalSpace // surfaceSpinFrameProjection p = f} = 2 := by
  let e : {p : surfaceSpinBundleCore.TotalSpace // surfaceSpinFrameProjection p = f} ≃
      {p : surfaceSpinBundleCore.TotalSpace //
        surfaceSpinBundleProjection p = surfaceOrientedFrameHomeomorph.symm f} :=
    Equiv.subtypeEquivRight fun p => surfaceOrientedFrameHomeomorph.toEquiv.eq_symm_apply.symm
  exact (Nat.card_congr e).trans (surfaceSpinBundleProjection_card_fiber _)

/-- The intrinsic frame projection intertwines the right Spin action with the Clifford vector
representation on every vector of the actual tangent fibre. -/
theorem surfaceSpinFrameProjection_rightTranslation
    (p : surfaceSpinBundleCore.TotalSpace) (s : SpinFour) (v : Fin 4 → ℝ) :
    (surfaceSpinFrameProjection (surfaceSpinBundleRightTranslation s p)).frame v =
      (surfaceSpinFrameProjection p).frame (s • v) :=
  surfaceSpinBundleProjection_frame_rightTranslation p s v

/-- The points above a fixed surface point form a torsor for the actual Spin group. -/
theorem surfaceSpinFrameProjection_existsUnique_rightTranslation
    (p q : surfaceSpinBundleCore.TotalSpace)
    (h : (surfaceSpinFrameProjection p).proj = (surfaceSpinFrameProjection q).proj) :
    ∃! s : SpinFour, surfaceSpinBundleRightTranslation s p = q := by
  rw [surfaceSpinFrameProjection_proj, surfaceSpinFrameProjection_proj] at h
  exact surfaceSpinBundleRightTranslation_existsUnique p q h

end Smoothability.Kummer
