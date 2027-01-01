/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SurfaceVolume
public import Smoothability.Topology.CanonicalLineThomClass

/-! # The actual Kummer canonical line, its Thom class and vanishing Euler class

This is a geometric construction on the original smooth surface. The tangent Wu comparison
is a separate outstanding theorem; none of the conclusions below asserts integral evenness.
-/

public section
noncomputable section

open Bundle CategoryTheory TauCeti

namespace Smoothability.Kummer

local instance surfaceCanonicalLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The actual canonical-line total space of the Kummer surface is a product. -/
@[expose] def surfaceCanonicalLineHomeomorph :
    TotalSpace CanonicalLineModel (CanonicalLine Surface) ≃ₜ Surface × ℂ :=
  canonicalLineTotalHomeomorph Surface surfaceVolumeForm surfaceVolumeForm_isHolomorphic
    surfaceVolumeForm_ne_zero

/-- This global trivialization retains the original point of the Kummer surface. -/
theorem surfaceCanonicalLineHomeomorph_fst
    (v : TotalSpace CanonicalLineModel (CanonicalLine Surface)) :
    (surfaceCanonicalLineHomeomorph v).1 = v.proj := rfl

/-- The original nowhere-zero holomorphic form constructs a global integral Thom class. -/
@[expose] def surfaceCanonicalThomClass :
    (thomPair CanonicalLineModel (CanonicalLine Surface)).singularCohomology Rℤ ℤ Rℤ
      (Module.finrank ℝ CanonicalLineModel) :=
  canonicalLineThomClass Surface surfaceVolumeForm surfaceVolumeForm_isHolomorphic
    surfaceVolumeForm_ne_zero

/-- Every original canonical fibre sees an integral generator of its actual local cohomology. -/
theorem surfaceCanonicalThomClass_isThom :
    IsThomClass CanonicalLineModel (CanonicalLine Surface) surfaceCanonicalThomClass :=
  canonicalLineThomClass_isThom Surface surfaceVolumeForm surfaceVolumeForm_isHolomorphic
    surfaceVolumeForm_ne_zero

/-- The actual Euler operator of the Kummer canonical line vanishes in every degree. -/
theorem surfaceCanonical_eulerMap_zero (n : ℕ) :
    eulerClass Rℤ ℤ Rℤ CanonicalLineModel (CanonicalLine Surface) n = 0 :=
  canonicalLine_eulerMap_eq_zero Surface surfaceVolumeForm surfaceVolumeForm_isHolomorphic
    surfaceVolumeForm_ne_zero n

/-- In particular, the Euler class of the actual constructed integral Thom class is zero. -/
theorem surfaceCanonicalThomClass_euler_zero :
    eulerClass Rℤ ℤ Rℤ CanonicalLineModel (CanonicalLine Surface)
      (Module.finrank ℝ CanonicalLineModel) surfaceCanonicalThomClass = 0 :=
  canonicalLineThomClass_euler_zero Surface surfaceVolumeForm surfaceVolumeForm_isHolomorphic
    surfaceVolumeForm_ne_zero

end Smoothability.Kummer
