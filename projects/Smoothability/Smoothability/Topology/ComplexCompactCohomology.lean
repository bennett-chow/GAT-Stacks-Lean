/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexLocalCohomology
public import Smoothability.Topology.IntegralRelativeCohomologyCoefficients
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.Euclidean

/-! # Positive-winding coordinates on actual compactly supported cohomology of the complex line -/

public section
noncomputable section

open DifferentialGeometry.Topology

namespace Smoothability

local instance complexCompactCohomologyLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

/-- Compact support and local support give the same original degree-two cohomology on `ℂ`. -/
@[expose] def complexLocalCompactCohomologyEquiv :
    integralRelativeCohomology 2 ({0}ᶜ : Set ℂ) ≃ₗ[ℤ]
      integralCompactlySupportedCohomology 2 ℂ :=
  LinearEquiv.ofBijective
    (integralRelativeToCompactlySupportedCohomology 2 ({0} : TopologicalSpace.Compacts ℂ))
    (integralRelativeToCompactlySupportedCohomology_singleton_bijective 2 (0 : ℂ))

/-- Integral coordinates fixed by positive winding on the actual complex line. -/
@[expose] def complexCompactCohomologyEquiv :
    integralCompactlySupportedCohomology 2 ℂ ≃ₗ[ℤ] ℤ :=
  complexLocalCompactCohomologyEquiv.symm.trans
    ((integralRelativeCohomologyModuleEquiv 2 ({0}ᶜ : Set ℂ)).trans
      complexLocalCohomologyEquiv)

/-- The actual local Thom class has compact-support coordinate one. -/
theorem complexCompactCohomologyEquiv_thom :
    complexCompactCohomologyEquiv
      (integralRelativeToCompactlySupportedCohomology 2 ({0} : TopologicalSpace.Compacts ℂ)
        ((integralRelativeCohomologyModuleEquiv 2 ({0}ᶜ : Set ℂ)).symm complexLocalThomClass)) =
      1 := by
  change complexLocalCohomologyEquiv ((integralRelativeCohomologyModuleEquiv 2 _)
    (complexLocalCompactCohomologyEquiv.symm (complexLocalCompactCohomologyEquiv _))) = 1
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, complexLocalCohomologyEquiv_thom]

end Smoothability
