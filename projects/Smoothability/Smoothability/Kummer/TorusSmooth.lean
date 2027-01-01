/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusCarrier
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import IndexTheory.Donaldson.Model4
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Geometry.Manifold.Instances.Real

/-! # The complex smooth atlas on the actual square torus -/

public section
noncomputable section

open Set Topology Filter IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- A choice of lifts used only to select local charts for the quotient topology. -/
@[expose] def torusSection : Torus → ℂ × ℂ :=
  torusProjection_surjective.hasRightInverse.choose

theorem torusSection_rightInverse : Function.RightInverse torusSection torusProjection :=
  torusProjection_surjective.hasRightInverse.choose_spec

instance torus_complex_chartedSpace : ChartedSpace (ℂ × ℂ) Torus :=
  isLocalHomeomorph_torusProjection.chartedSpaceOfRightInverse torusSection_rightInverse

/-- Any two lifts of the same torus point differ by a complex translation that
commutes with the actual lattice projection everywhere. -/
theorem torusProjection_deck (z w : ℂ × ℂ) (h : torusProjection z = torusProjection w) :
    ∃ φ : (ℂ × ℂ) → (ℂ × ℂ), ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ φ z ∧
      φ z = w ∧ torusProjection ∘ φ =ᶠ[𝓝 z] torusProjection := by
  refine ⟨fun x => x + (w - z),
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by abel_nf, ?_⟩
  exact Eventually.of_forall fun x => by
    change torusProjection (x + (w - z)) = torusProjection x
    rw [map_add, map_sub, h, sub_self, add_zero]

/-- The quotient atlas is holomorphic because its local changes are translations. -/
instance torus_complex_isManifold : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Torus :=
  isLocalHomeomorph_torusProjection.isManifold_chartedSpaceOfRightInverse
    torusSection_rightInverse torusProjection_deck

/-- The original lattice projection is a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_torusProjection :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ torusProjection :=
  isLocalHomeomorph_torusProjection.isLocalDiffeomorph_chartedSpaceOfRightInverse
    torusSection_rightInverse torusProjection_deck

theorem contMDiff_torusProjection :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ torusProjection :=
  isLocalHomeomorph_torusProjection.contMDiff_chartedSpaceOfRightInverse
    torusSection_rightInverse torusProjection_deck

/-- The complex chart model expressed in the common real four-dimensional model. -/
def torusModelEquiv : (ℂ × ℂ) ≃L[ℝ] Model4 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Model4, Module.finrank_prod])

instance torus_real_chartedSpace : ChartedSpace Model4 Torus :=
  DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph torusModelEquiv.toHomeomorph

instance torus_real_isManifold : IsManifold (𝓡 4) ∞ Torus := by
  let : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ Torus :=
    (inferInstance : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Torus).restrictScalars ℝ
  exact DifferentialGeometry.Manifold.isManifold_transHomeomorph
    𝓘(ℝ, ℂ × ℂ) (𝓡 4) torusModelEquiv.toHomeomorph torusModelEquiv (fun _ => rfl)

end Smoothability.Kummer
