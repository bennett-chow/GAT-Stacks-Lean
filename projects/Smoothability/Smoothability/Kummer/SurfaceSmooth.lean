/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Topology
public import Smoothability.Kummer.AttachmentSmooth

/-! # The actual resolved Kummer carrier is a compact smooth four-manifold -/

public section
noncomputable section

open Set Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- The original atlas on the actual sixteen-point resolution is holomorphic. -/
instance surface_complex_isManifold : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Surface :=
  OpenGluing.isManifold kummerGluing contMDiff_kummerGluing contMDiff_kummerGluing_symm

/-- The same fixed compact Hausdorff carrier, with the same real charts, is a
smooth real four-manifold. -/
instance surface_real_isManifold : IsManifold (𝓡 4) ∞ Surface := by
  let : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ Surface :=
    (inferInstance : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Surface).restrictScalars ℝ
  exact DifferentialGeometry.Manifold.isManifold_transHomeomorph
    𝓘(ℝ, ℂ × ℂ) (𝓡 4) resolutionModelEquiv.toHomeomorph
    resolutionModelEquiv (fun _ => rfl)

/-- The regular torus quotient retains its smooth local identification in the surface. -/
theorem isLocalDiffeomorph_surfaceLeft :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (OpenGluing.left kummerGluing) :=
  OpenGluing.isLocalDiffeomorph_left kummerGluing
    contMDiff_kummerGluing contMDiff_kummerGluing_symm

/-- Each resolution piece retains its smooth local identification in the surface. -/
theorem isLocalDiffeomorph_surfaceRight :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (OpenGluing.right kummerGluing) :=
  OpenGluing.isLocalDiffeomorph_right kummerGluing
    contMDiff_kummerGluing contMDiff_kummerGluing_symm

end Smoothability.Kummer
