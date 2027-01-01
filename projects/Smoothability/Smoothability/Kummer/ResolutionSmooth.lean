/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionCharts
public import IndexTheory.Donaldson.Model4
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Geometry.Manifold.Instances.Real

/-! # Complex and real smooth structures on the quadratic-cone resolution -/

public section
noncomputable section

open Set Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- The actual degree-minus-two chart transition is holomorphic, including
along the exceptional curve wherever both charts are defined. -/
theorem contMDiff_resolutionTransition :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ resolutionTransition := by
  apply (ContMDiff.subtypeVal_comp_iff resolutionOverlap _).mp
  intro x
  change ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
    (fun z : resolutionOverlap => (z.1.1 * z.1.2 ^ 2, z.1.2⁻¹)) x
  apply (contMDiffAt_subtype_iff (U := resolutionOverlap)
    (f := fun z : ℂ × ℂ => (z.1 * z.2 ^ 2, z.2⁻¹))).mpr
  exact ((contDiffAt_fst.mul (contDiffAt_snd.pow 2)).prodMk
    (contDiffAt_snd.inv x.property)).contMDiffAt

/-- The gluing atlas is a complex smooth surface. -/
instance resolution_complex_isManifold : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Resolution :=
  OpenGluing.isManifold resolutionTransition contMDiff_resolutionTransition
    contMDiff_resolutionTransition

/-- The real four-dimensional coordinate identification for the resolution. -/
def resolutionModelEquiv : (ℂ × ℂ) ≃L[ℝ] Model4 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Model4, Module.finrank_prod])

/-- The complex resolution atlas, expressed in the shared real four-dimensional model. -/
instance resolution_real_chartedSpace : ChartedSpace Model4 Resolution :=
  DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph resolutionModelEquiv.toHomeomorph

/-- The actual Hausdorff resolution is a smooth real four-manifold. -/
instance resolution_real_isManifold : IsManifold (𝓡 4) ∞ Resolution := by
  let : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ Resolution :=
    (inferInstance : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Resolution).restrictScalars ℝ
  exact DifferentialGeometry.Manifold.isManifold_transHomeomorph
    𝓘(ℝ, ℂ × ℂ) (𝓡 4) resolutionModelEquiv.toHomeomorph
    resolutionModelEquiv (fun _ => rfl)

end Smoothability.Kummer
