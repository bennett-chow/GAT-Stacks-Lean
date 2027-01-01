/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. Adapted DifferentialGeometry
material at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342 remains under
Apache License 2.0. See LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
import DifferentialGeometry.Geometry.Exponential.Variation.EndpointShape
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import HarmonicMaps.Geometry.Riemannian.JacobiEndpointBounds
import HarmonicMaps.Geometry.Riemannian.SectionalJacobiBounds

/-!
# Quantitative Hessians of an actual exponential inverse branch

Use the same inverse branch, initial vector and endpoint Jacobi field.
The lower and upper estimates combine into an absolute quadratic-form error.
Adapted endpoint-Hessian proof pattern: DifferentialGeometry
Geometry/Exponential/Variation/EndpointShape.lean.
Source: Chapter4, l:stationary:radial_hessian_error, V129.
-/

section
noncomputable section
open Bundle Manifold Filter Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Quantitative lower bound for the Hessian of the same supplied inverse
branch's half squared radius. Curvature is evaluated along the actual intrinsic
geodesic on [0,1], so κ already includes its squared speed. -/
theorem branchEnergy_hess_lower_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g} {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hcurv : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
        g.inner (γ t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
            v (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) v ≤
          κ * g.inner (γ t) v v)
    (Y : TangentSpace I (expMapIntrinsic (I := I) g hEnorm p u)) :
    (1 - 4 * κ / Real.pi ^ 2) *
        g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y ≤
      hessFun (I := I) g (branchEnergy (I := I) g B)
        (expMapIntrinsic (I := I) g hEnorm p u) Y Y := by
  classical
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨w, hw⟩ := exists_intrinsicJacobi_one_eq (I := I) g hEnorm p B hu Y
  let J := intrinsicJacobi (I := I) g hEnorm p u w
  have hJw : J 1 = Y := hw
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hp := jacobi_pair_at_one_lower_bound g γ J isOpen_univ (subset_univ _)
    (hγ.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contMDiffOn
    (fun t _ => (intrinsicJacobi_diff (I := I) g hEnorm p u w t).1)
    (fun t _ => (intrinsicJacobi_diff (I := I) g hEnorm p u w t).2)
    (fun t _ => intrinsic_jacobi (I := I) g hEnorm p (u : E) (w : E) t)
    (intrinsicJacobi_zero (I := I) g hEnorm p u w) hκ0 hκ
    (fun t ht => hcurv t ht (J t))
  have hh := branchEnergy_hess (I := I) B (u := u) (w₁ := w) (w₂ := w) hu
  change hessFun (I := I) g (branchEnergy (I := I) g B) (γ 1) (J 1) (J 1) =
    g.inner (γ 1) (covDerivAlong (I := I) g γ J 1) (J 1) at hh
  rw [← hh] at hp
  simpa only [hJw, γ, expMapIntrinsic_def] using! hp

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

end

section
noncomputable section
open Bundle Manifold Filter Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Quantitative upper bound for the Hessian of the same supplied inverse
branch's half squared radius. Curvature is evaluated along the actual intrinsic
geodesic on [0,1], so κ already includes its squared speed. -/
theorem branchEnergy_hess_upper_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g} {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    {κ : ℝ} (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hupper : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
        g.inner (γ t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
            v (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) v ≤
          κ * g.inner (γ t) v v)
    (hlower : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
        -(κ * g.inner (γ t) v v) ≤ g.inner (γ t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
            v (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) v)
    (Y : TangentSpace I (expMapIntrinsic (I := I) g hEnorm p u)) :
    hessFun (I := I) g (branchEnergy (I := I) g B)
        (expMapIntrinsic (I := I) g hEnorm p u) Y Y ≤
      (1 + κ / 3) * g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y := by
  classical
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨w, hw⟩ := exists_intrinsicJacobi_one_eq (I := I) g hEnorm p B hu Y
  let J := intrinsicJacobi (I := I) g hEnorm p u w
  have hJw : J 1 = Y := hw
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hp := jacobi_pair_at_one_upper_bound g γ hγ J
    (fun t _ => (intrinsicJacobi_diff (I := I) g hEnorm p u w t).1)
    (fun t _ => (intrinsicJacobi_diff (I := I) g hEnorm p u w t).2)
    (fun t _ => intrinsic_jacobi (I := I) g hEnorm p (u : E) (w : E) t)
    (intrinsicJacobi_zero (I := I) g hEnorm p u w) hκ hupper hlower
  have hh := branchEnergy_hess (I := I) B (u := u) (w₁ := w) (w₂ := w) hu
  change hessFun (I := I) g (branchEnergy (I := I) g B) (γ 1) (J 1) (J 1) =
    g.inner (γ 1) (covDerivAlong (I := I) g γ J 1) (J 1) at hh
  rw [← hh] at hp
  simpa only [hJw, γ, expMapIntrinsic_def] using! hp

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

end

section
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual Hessian of the same supplied branch differs from its metric by at
most κ times the metric quadratic form. The curvature input concerns the actual
Jacobi coefficient along the intrinsic geodesic and all its tangent vectors. -/
theorem abs_branchEnergy_hess_sub_inner_le
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g} {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hcurv : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ Z : TangentSpace I (γ t),
        |g.inner (γ t)
          (riemannOp (LeviCivita (I := I) g) (γ t) Z
            (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) Z| ≤
          κ * g.inner (γ t) Z Z)
    (Y : TangentSpace I (expMapIntrinsic (I := I) g hEnorm p u)) :
    |hessFun (I := I) g (branchEnergy (I := I) g B)
        (expMapIntrinsic (I := I) g hEnorm p u) Y Y -
      g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y| ≤
      κ * g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y := by
  have hlo := branchEnergy_hess_lower_bound B hu hκ0 hκ
    (fun t ht Z => (abs_le.mp (hcurv t ht Z)).2) Y
  have hup := branchEnergy_hess_upper_bound B hu hκ
    (fun t ht Z => (abs_le.mp (hcurv t ht Z)).2)
    (fun t ht Z => (abs_le.mp (hcurv t ht Z)).1) Y
  have hY := DifferentialGeometry.metric_inner_self_nonneg g
    (expMapIntrinsic (I := I) g hEnorm p u) Y
  have hpi : 4 ≤ Real.pi ^ 2 := by
    nlinarith [Real.two_le_pi, sq_nonneg (Real.pi - 2)]
  have hcoef : 4 * κ / Real.pi ^ 2 ≤ κ := by
    apply (div_le_iff₀ (pow_pos Real.pi_pos 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hpi hκ0]
  have hlo' := (mul_le_mul_of_nonneg_right
    (show 1 - κ ≤ 1 - 4 * κ / Real.pi ^ 2 by linarith) hY).trans hlo
  have hup' := hup.trans (mul_le_mul_of_nonneg_right
    (show 1 + κ / 3 ≤ 1 + κ by linarith) hY)
  exact abs_le.mpr ⟨by linarith [hlo'], by linarith [hup']⟩

/-- Sectional curvature bounded in absolute value by K² along the actual
intrinsic geodesic yields the same-branch Hessian error with the exact speed
factor K²gₚ(u,u). The zero velocity and zero curvature cases require no division. -/
theorem abs_branchEnergy_hess_sub_inner_le_of_sectional_bound
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g} {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    {K : ℝ} (hsmall : K ^ 2 * g.inner p u u ≤ (Real.pi / 2) ^ 2)
    (hsec : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v w : TangentSpace I (γ t),
        LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g (γ t) v w| ≤ K ^ 2)
    (Y : TangentSpace I (expMapIntrinsic (I := I) g hEnorm p u)) :
    |hessFun (I := I) g (branchEnergy (I := I) g B)
        (expMapIntrinsic (I := I) g hEnorm p u) Y Y -
      g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y| ≤
      (K ^ 2 * g.inner p u u) *
        g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y := by
  apply abs_branchEnergy_hess_sub_inner_le B hu
    (mul_nonneg (sq_nonneg K) (DifferentialGeometry.metric_inner_self_nonneg g p u))
    hsmall
  dsimp only
  intro t ht Z
  exact intrinsicGeodesic_abs_curvature_le_speedSq g hEnorm p u (hsec t ht) Z

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

end
