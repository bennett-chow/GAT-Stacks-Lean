/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.UnorientedInvariants
public import Smoothability.Topology.Smoothable
public import Smoothability.Topology.ComplexProjectiveSimplyConnected
public import Smoothability.LinearAlgebra.BilinearForm.RankOne
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective

/-! # The actual smooth projective-plane witness with unit integral intersection form -/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- The complex projective plane as the actual sphere quotient by unit complex scalars. -/
abbrev ProjectivePlane := TauCeti.ComplexProjectiveSpace 2

/-- The real vector-space identification used for the four-dimensional chart model. -/
def projectivePlaneModelEquiv : (Fin 2 → ℂ) ≃L[ℝ] Model4 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Model4, Module.finrank_pi_fintype])

/-- The complex affine charts, read in the real four-dimensional model. -/
instance projectivePlane_chartedSpace : ChartedSpace Model4 ProjectivePlane :=
  DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph
    projectivePlaneModelEquiv.toHomeomorph

/-- Holomorphic transitions restrict to real smooth transitions and remain smooth
after the model isomorphism. -/
instance projectivePlane_isManifold : IsManifold (𝓡 4) ∞ ProjectivePlane := by
  let : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ ProjectivePlane :=
    (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ ProjectivePlane).restrictScalars ℝ
  exact DifferentialGeometry.Manifold.isManifold_transHomeomorph
    𝓘(ℝ, Fin 2 → ℂ) (𝓡 4) projectivePlaneModelEquiv.toHomeomorph
    projectivePlaneModelEquiv (fun _ => rfl)

/-- The projective plane is smoothable on its actual quotient topology. -/
theorem projectivePlane_smoothable : Smoothable (𝓡 4) ProjectivePlane :=
  smoothable_of_isManifold

/-- Cellular-to-singular comparison computes the actual second integral homology as the integers. -/
def projectivePlaneHomologyTwoEquiv : integralSingularHomology 2 ProjectivePlane ≃ₗ[ℤ] ℤ :=
  (TauCeti.ComplexProjectiveSpace.singularHomologyIso (A := ModuleCat.{0} ℤ)
    integralSingularCoefficients
    (n := 2) (i := 1) (by omega)).toLinearEquiv.trans ULift.moduleEquiv

/-- Actual integral H² is the integers through the natural universal-coefficient evaluation map. -/
def projectivePlaneIntegralH2Equiv : IntegralH2 ProjectivePlane ≃ₗ[ℤ] ℤ :=
  (integralEvaluationTwoEquiv (X := ProjectivePlane)).trans
    ((LinearEquiv.arrowCongr projectivePlaneHomologyTwoEquiv (LinearEquiv.refl ℤ ℤ)).trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))

/-- The second Betti number of the actual projective plane is one. -/
theorem projectivePlane_integralH2_finrank : Module.finrank ℤ (IntegralH2 ProjectivePlane) = 1 := by
  rw [projectivePlaneIntegralH2Equiv.finrank_eq, Module.finrank_self]

/-- With either fundamental class, the actual integral pairing is signed standard. -/
theorem projectivePlane_intersectionForm_signedStandard
    (u : integralSingularHomology 4 ProjectivePlane) (hu : IsFundamentalClass4 u) :
    IsSignedStandard (intersectionForm u) := by
  let := intersectionForm_isPerfPair u hu
  exact (intersectionForm u).isSignedStandard_of_equiv_int projectivePlaneIntegralH2Equiv

/-- Choose the orientation in which the actual projective-plane form is positive standard. -/
theorem projectivePlane_positive_fundamentalClass :
    ∃ u : integralSingularHomology 4 ProjectivePlane, IsFundamentalClass4 u ∧
      IsStandard (intersectionForm u) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 ProjectivePlane
  rcases projectivePlane_intersectionForm_signedStandard u hu with h | h
  · exact ⟨u, hu, h⟩
  · exact ⟨-u, isFundamentalClass4_neg u hu, by simpa only [intersectionForm_neg] using h⟩

/-- The projective-plane witness realizes the rank-one positive unit lattice by an actual
integral equivalence, with the pairing equation retained. -/
theorem projectivePlane_realizes_positive_unit :
    ∃ u : integralSingularHomology 4 ProjectivePlane, IsFundamentalClass4 u ∧
      ∃ e : IntegralH2 ProjectivePlane ≃ₗ[ℤ] (Fin 1 → ℤ),
        ∀ x y, intersectionForm u x y = standardForm 1 (e x) (e y) := by
  obtain ⟨u, hu, hstd⟩ := projectivePlane_positive_fundamentalClass
  have h := isStandard_with_finrank (intersectionForm u) hstd
  rw [projectivePlane_integralH2_finrank] at h
  exact ⟨u, hu, h⟩

/-- Every orientation of the actual projective plane has an odd integral pairing. -/
theorem projectivePlane_intersectionForm_odd
    (u : integralSingularHomology 4 ProjectivePlane) (hu : IsFundamentalClass4 u) :
    ¬∀ a : IntegralH2 ProjectivePlane, Even (intersectionForm u a a) := by
  obtain ⟨v, hv, e, he⟩ := projectivePlane_realizes_positive_unit
  intro h
  have hvE := (Smoothability.intersectionForm_even_iff u v hu hv).mpr h
  have h1 := hvE (e.symm (fun _ => 1))
  rw [he, LinearEquiv.apply_symm_apply, standardForm_apply] at h1
  norm_num at h1

end Smoothability.Realization
