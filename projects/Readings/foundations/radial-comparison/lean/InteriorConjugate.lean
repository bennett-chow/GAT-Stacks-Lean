/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation.NegativeDirection

/-! # Two consequences of an interior conjugate point

The geometric negative-direction and minimizing-segment theorems are due to the
DifferentialGeometry contributors, at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
-/
noncomputable section

namespace RicciFlow.Geometry.InteriorConjugate

open Set Filter Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

-- BEGIN READER smooth_negative_direction
theorem smooth_negative_direction
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {L c : ℝ} {U : Set ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (J t) : TangentBundle I M)) U)
    (hU : IsOpen U) (hsub : Icc (0 : ℝ) L ⊆ U)
    (hgeo : IsGeodesicOn (I := I) g γ (Icc 0 L))
    (hJac : ∀ t ∈ Ioo (0 : ℝ) L, IsJacobiAt (I := I) g γ J t)
    (hvel : 0 < g.inner (γ 0) (curveVelocity (I := I) γ 0) (curveVelocity (I := I) γ 0))
    (hc : c ∈ Ioo (0 : ℝ) L) (hJ0 : J 0 = 0) (hJc : J c = 0)
    (hDJ0 : covDerivAlong (I := I) g γ J 0 ≠ 0) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M)) ∧
      (∀ t ∈ Icc (0 : ℝ) L, g.inner (γ t) (V t) (curveVelocity (I := I) γ t) = 0) ∧
      V 0 = 0 ∧ V L = 0 ∧ indexForm (I := I) g γ 0 L V V < 0 := by
  exact exists_contMDiff_indexForm_neg_of_isJacobiAt g γ J hγ hJ hU hsub hgeo hJac
    hvel hc hJ0 hJc hDJ0
-- END READER smooth_negative_direction

-- BEGIN READER shorter_fixed_endpoint_curve
theorem shorter_fixed_endpoint_curve
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {L c : ℝ} {U : Set ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (J t) : TangentBundle I M)) U)
    (hU : IsOpen U) (hsub : Icc (0 : ℝ) L ⊆ U)
    (hgeo : IsGeodesicOn (I := I) g γ (Icc 0 L))
    (hJac : ∀ t ∈ Ioo (0 : ℝ) L, IsJacobiAt (I := I) g γ J t)
    (hunit : g.inner (γ 0) (curveVelocity (I := I) γ 0) (curveVelocity (I := I) γ 0) = 1)
    (hc : c ∈ Ioo (0 : ℝ) L) (hJ0 : J 0 = 0) (hJc : J c = 0)
    (hDJ0 : covDerivAlong (I := I) g γ J 0 ≠ 0) :
    ∃ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) ∧
      η 0 = γ 0 ∧ η L = γ L ∧ arcLength (I := I) g η 0 L < arcLength (I := I) g γ 0 L := by
  by_contra! h
  exact (jacobi_field_ne_zero_of_minimising_geodesic g γ J hγ hJ hU hsub hgeo
    hJac hunit h hc hJ0 hDJ0) hJc
-- END READER shorter_fixed_endpoint_curve

end RicciFlow.Geometry.InteriorConjugate
