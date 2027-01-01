/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix

/-! # The canonical and anticanonical bundles

The canonical fiber is the space of complex top alternating covariant forms on the
complex tangent space. The anticanonical fiber is its complex continuous dual.
Their total-space topology and smooth bundle atlases are the induced alternating-map
and Hom atlases, rather than the product topology on the definitionally constant fibers.
-/

noncomputable section

open scoped Manifold ContDiff
open Bundle

namespace RicciFlow.Geometry.Kahler

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Model of the bundle of holomorphic top covariant forms. -/
abbrev CanonicalModel := E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ

/-- The actual top alternating complex cotangent bundle. -/
abbrev CanonicalBundle :=
  Bundle.continuousAlternatingMap ℂ (Fin (Module.finrank ℂ E)) E
    (TangentSpace 𝓘(ℂ, E) : M → Type _) ℂ (Bundle.Trivial M ℂ)

/-- The determinant tangent line model, represented as the dual of top covectors. -/
abbrev AnticanonicalModel := CanonicalModel E →L[ℂ] ℂ

/-- The anticanonical bundle, dual to the top alternating complex cotangent bundle. -/
abbrev AnticanonicalBundle (x : M) := CanonicalBundle E M x →L[ℂ] Bundle.Trivial M ℂ x

/-- The canonical atlas is the induced alternating-map atlas of the complex tangent bundle. -/
theorem canonicalBundle_smooth :
    ContMDiffVectorBundle ∞ (CanonicalModel E) (CanonicalBundle E M) 𝓘(ℂ, E) := by
  infer_instance

/-- The anticanonical atlas is the dual atlas of the canonical bundle. -/
theorem anticanonicalBundle_smooth :
    ContMDiffVectorBundle ∞ (AnticanonicalModel E) (AnticanonicalBundle E M) 𝓘(ℂ, E) := by
  infer_instance

/-- Canonical local trivialization induced by the complex tangent trivialization. -/
abbrev canonicalTrivialization (x₀ : M) :
    Trivialization (CanonicalModel E) (π (CanonicalModel E) (CanonicalBundle E M)) :=
  trivializationAt (CanonicalModel E) (CanonicalBundle E M) x₀

/-- Anticanonical local trivialization induced by the dual canonical atlas. -/
abbrev anticanonicalTrivialization (x₀ : M) :
    Trivialization (AnticanonicalModel E)
      (π (AnticanonicalModel E) (AnticanonicalBundle E M)) :=
  trivializationAt (AnticanonicalModel E) (AnticanonicalBundle E M) x₀

/-- Canonical coordinates use the pullback by the inverse tangent coordinate map. -/
theorem canonicalTrivialization_apply (x₀ x : M) (L : CanonicalBundle E M x) :
    (canonicalTrivialization E M x₀ ⟨x, L⟩).2 =
      L.compContinuousLinearMap
        ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ x) := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  ext v
  simp [ContinuousAlternatingMap.inCoordinates]

section Dimension

variable [FiniteDimensional ℂ E]

/-- The determinant alternating form of a basis, with its actual continuity. -/
def continuousBasisDet (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    CanonicalModel E :=
  { b.det with
    cont := by
      change Continuous (fun v => b.det v)
      simp only [Module.Basis.det_apply]
      apply Continuous.matrix_det
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j) }

/-- Evaluating a top form on a basis gives its scalar coordinate. -/
def canonicalBasisEquiv (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    CanonicalModel E ≃ₗ[ℂ] ℂ where
  toFun L := L b
  invFun c := c • continuousBasisDet E b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv L := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact (L.toAlternatingMap.eq_smul_basis_det b).symm
  right_inv c := by
    change c * b.det b = c
    rw [Module.Basis.det_self, mul_one]

/-- The space of top complex covectors has complex dimension one. -/
theorem canonicalModel_finrank : Module.finrank ℂ (CanonicalModel E) = 1 := by
  rw [(canonicalBasisEquiv E (Module.finBasis ℂ E)).finrank_eq]
  exact Module.finrank_self ℂ

/-- Top complex covectors form a finite-dimensional vector space. -/
instance canonicalModel_finiteDimensional : FiniteDimensional ℂ (CanonicalModel E) :=
  FiniteDimensional.of_injective
    (canonicalBasisEquiv E (Module.finBasis ℂ E)).toLinearMap
    (canonicalBasisEquiv E (Module.finBasis ℂ E)).injective

/-- Basis evaluation as a continuous linear equivalence. -/
def canonicalBasisContinuousEquiv (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    CanonicalModel E ≃L[ℂ] ℂ :=
  (canonicalBasisEquiv E b).toContinuousLinearEquiv

/-- Scalar coordinate on the anticanonical fiber, evaluated on the basis determinant form. -/
def anticanonicalBasisEquiv (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    AnticanonicalModel E ≃ₗ[ℂ] ℂ where
  toFun s := s (continuousBasisDet E b)
  invFun c := c • (canonicalBasisContinuousEquiv E b).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv s := by
    ext L
    change s (continuousBasisDet E b) * L b = s L
    rw [mul_comm]
    have hL : L = (L b) • continuousBasisDet E b :=
      (canonicalBasisEquiv E b).symm_apply_apply L |>.symm
    conv_rhs => rw [hL, map_smul]
    rfl
  right_inv c := by
    change c * (continuousBasisDet E b) b = c
    change c * b.det b = c
    rw [Module.Basis.det_self, mul_one]

/-- The anticanonical model is a complex line. -/
theorem anticanonicalModel_finrank : Module.finrank ℂ (AnticanonicalModel E) = 1 := by
  rw [(anticanonicalBasisEquiv E (Module.finBasis ℂ E)).finrank_eq]
  exact Module.finrank_self ℂ

end Dimension

end RicciFlow.Geometry.Kahler
