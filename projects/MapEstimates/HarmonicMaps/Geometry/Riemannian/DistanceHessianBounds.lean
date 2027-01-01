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
import DifferentialGeometry.Geometry.Exponential.MinimizingVector
import DifferentialGeometry.Geometry.Exponential.Variation.EndpointShape
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.CurvatureBound
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.Inverse.Branch
import HarmonicMaps.Geometry.Riemannian.BranchHessianBounds
import HarmonicMaps.Geometry.Riemannian.IntrinsicInjectivityRadius

/-!
# The actual squared-distance Hessian on a specified intrinsic ball

Genuine minimizing-vector uniqueness gives a neighborhood distance germ.
Strict curvature-length smallness constructs the inverse branch. The ball
primary derives uniqueness and curvature-window containment from injectivity
on the actual metric-length tangent ball and curvature on the actual source
ball. No branch or Hessian estimate is supplied. Completeness is explicit.
Source: Chapter4, l:stationary:radial_hessian_error, V129.
-/

section
noncomputable section
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual half squared-distance Hessian agrees with the Hessian of the
same supplied inverse branch at an endpoint with a unique minimizing initial
vector. The neighborhood equality is derived from that geometric uniqueness. -/
theorem squaredDistance_hess_eq_branchEnergy_of_unique_minimizer
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g} {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (huniq : ∀ v : TangentSpace I p,
      expMapIntrinsic (I := I) g hEnorm p v = expMapIntrinsic (I := I) g hEnorm p u →
      Real.sqrt (g.inner p v v) =
        (riemannianEDist I p (expMapIntrinsic (I := I) g hEnorm p u)).toReal → v = u) :
    hessFun (I := I) g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2)
        (expMapIntrinsic (I := I) g hEnorm p u) =
      hessFun (I := I) g (branchEnergy (I := I) g B)
        (expMapIntrinsic (I := I) g hEnorm p u) := by
  have hmem : ∀ᶠ z in 𝓝 (expMapIntrinsic (I := I) g hEnorm p u),
      (minimizingVec (I := I) g hEnorm p z : E) ∈ B.hom.source :=
    tendsto_minimizingVec_of_unique g hEnorm huniq (B.hom.open_source.mem_nhds hu)
  exact (hessFun_congr (I := I) g (branchEnergy_min_germ g hEnorm B hmem)).symm

/-- Actual sectional curvature bounded by K² along the minimizing geodesic
controls the actual half squared-distance Hessian at its endpoint. The radius
factor is the actual Riemannian distance, obtained from the unique minimizing
initial vector. The zero-velocity case is included without division. -/
theorem abs_squaredDistance_hess_sub_inner_le_of_unique_minimizer
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) g} {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (huniq : ∀ v : TangentSpace I p,
      expMapIntrinsic (I := I) g hEnorm p v = expMapIntrinsic (I := I) g hEnorm p u →
      Real.sqrt (g.inner p v v) =
        (riemannianEDist I p (expMapIntrinsic (I := I) g hEnorm p u)).toReal → v = u)
    {K : ℝ} (hsmall : K ^ 2 * g.inner p u u ≤ (Real.pi / 2) ^ 2)
    (hsec : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v w : TangentSpace I (γ t),
        LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g (γ t) v w| ≤ K ^ 2)
    (Y : TangentSpace I (expMapIntrinsic (I := I) g hEnorm p u)) :
    |hessFun (I := I) g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2)
        (expMapIntrinsic (I := I) g hEnorm p u) Y Y -
      g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y| ≤
      (K ^ 2 * (riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p u)).toReal ^ 2) *
        g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y := by
  have hv : minimizingVec (I := I) g hEnorm p
      (expMapIntrinsic (I := I) g hEnorm p u) = u :=
    huniq _ (minimizingVec_exp g hEnorm p _) (minimizingVec_len g hEnorm p _)
  have hlen := minimizingVec_len g hEnorm p
    (expMapIntrinsic (I := I) g hEnorm p u)
  rw [hv] at hlen
  have hs : g.inner p u u =
      (riemannianEDist I p (expMapIntrinsic (I := I) g hEnorm p u)).toReal ^ 2 := by
    rw [← hlen, Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g p u)]
  rw [squaredDistance_hess_eq_branchEnergy_of_unique_minimizer B hu huniq, ← hs]
  exact abs_branchEnergy_hess_sub_inner_le_of_sectional_bound B hu hsmall hsec Y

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

/-- Actual sectional control at a short initial vector constructs a smooth
local inverse of the exponential map containing that same vector. -/
theorem exists_exponentialInverseBranch_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (u : TangentSpace I p) {K : ℝ}
    (hsmall : K ^ 2 * g.inner p u u < (Real.pi / 2) ^ 2)
    (hsec : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v w : TangentSpace I (γ t),
        LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g (γ t) v w| ≤ K ^ 2) :
    ∃ B : ExponentialInverseBranch (I := I) g hEnorm p,
      tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source := by
  have hu : u ∈ expDomain (I := I) g p := by
    rw [expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact mem_univ _
  have hinj := injective_mfderiv_expMap_of_curvature_upper_bound g p (u : E) hu
    hsmall (by
      rw [radialCurve_eq_intrinsicGeodesic g hEnorm p u]
      intro t ht Z
      exact (abs_le.mp
        (intrinsicGeodesic_abs_curvature_le_speedSq g hEnorm p u (hsec t ht) Z)).2)
  have heq : (fun z : E => expMapIntrinsic (I := I) g hEnorm p
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z)) =
      (fun z : E => expMap (I := I) g p (show TangentSpace I p from z)) := by
    funext z
    rw [tangentSpaceModelContinuousLinearEquiv_symm_apply, expMap_eq_expMapIntrinsic g hEnorm p]
  apply branch_of_not_conj g hEnorm
  intro hc
  apply hc
  rw [heq, tangentSpaceModelContinuousLinearEquiv_apply]
  intro v w hvw
  exact hinj hvw

/-- The squared-distance Hessian bound with no supplied inverse branch.
The branch is obtained from the strict curvature-length threshold, and the
distance germ follows from genuine minimizing-vector uniqueness. -/
theorem abs_squaredDistance_hess_sub_inner_le_of_sectional_unique
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (u : TangentSpace I p)
    (huniq : ∀ v : TangentSpace I p,
      expMapIntrinsic (I := I) g hEnorm p v = expMapIntrinsic (I := I) g hEnorm p u →
      Real.sqrt (g.inner p v v) =
        (riemannianEDist I p (expMapIntrinsic (I := I) g hEnorm p u)).toReal → v = u)
    {K : ℝ} (hsmall : K ^ 2 * g.inner p u u < (Real.pi / 2) ^ 2)
    (hsec : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v w : TangentSpace I (γ t),
        LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g (γ t) v w| ≤ K ^ 2)
    (Y : TangentSpace I (expMapIntrinsic (I := I) g hEnorm p u)) :
    |hessFun (I := I) g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2)
        (expMapIntrinsic (I := I) g hEnorm p u) Y Y -
      g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y| ≤
      (K ^ 2 * (riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p u)).toReal ^ 2) *
        g.inner (expMapIntrinsic (I := I) g hEnorm p u) Y Y := by
  obtain ⟨B, hu⟩ := exists_exponentialInverseBranch_of_sectional_bound
    g hEnorm p u hsmall hsec
  exact abs_squaredDistance_hess_sub_inner_le_of_unique_minimizer
    B hu huniq hsmall.le hsec Y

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Sectional control on an actual Riemannian ball and injectivity on the
matching metric-length tangent ball give a two-sided squared-distance Hessian
estimate throughout that ball, including its center. -/
theorem abs_squaredDistance_hess_sub_inner_le_on_intrinsic_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {K R : ℝ} (hR : 0 < R)
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : Set.InjOn (expMapIntrinsic (I := I) g hEnorm p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g z v w| ≤ K ^ 2)
    (q : M) (hq : (riemannianEDist I p q).toReal < R)
    (Y : TangentSpace I q) :
    |hessFun (I := I) g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2)
        q Y Y - g.inner q Y Y| ≤
      (K ^ 2 * (riemannianEDist I p q).toReal ^ 2) * g.inner q Y Y := by
  let u := minimizingVec (I := I) g hEnorm p q
  have huexp : expMapIntrinsic (I := I) g hEnorm p u = q :=
    minimizingVec_exp g hEnorm p q
  have hulen : Real.sqrt (g.inner p u u) = (riemannianEDist I p q).toReal :=
    minimizingVec_len g hEnorm p q
  have huR : u ∈ {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R} := by
    change Real.sqrt (g.inner p u u) < R
    rw [hulen]
    exact hq
  have husq : g.inner p u u = (riemannianEDist I p q).toReal ^ 2 := by
    rw [← hulen, Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g p u)]
  have hsmallu : K ^ 2 * g.inner p u u < (Real.pi / 2) ^ 2 := by
    rw [husq]
    apply lt_of_le_of_lt _ hsmall
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ ENNReal.toReal_nonneg hR.le).mpr hq.le) (sq_nonneg K)
  have huniq : ∀ v : TangentSpace I p,
      expMapIntrinsic (I := I) g hEnorm p v = expMapIntrinsic (I := I) g hEnorm p u →
      Real.sqrt (g.inner p v v) =
        (riemannianEDist I p (expMapIntrinsic (I := I) g hEnorm p u)).toReal → v = u := by
    intro v hv hlen
    apply hinj _ huR hv
    change Real.sqrt (g.inner p v v) < R
    rw [hlen, huexp]
    exact hq
  have hcurv : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v w : TangentSpace I (γ t),
        LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g (γ t) v w| ≤ K ^ 2 := by
    dsimp only
    intro t ht v w hLI
    apply hsec _ _ v w hLI
    have hb := intrinsicGeodesic_riemannianEDist_le g hEnorm p u ht.1.le
    rw [intrinsicGeodesic_zero, sub_zero] at hb
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) ht.1.le)] at hr
    exact (hr.trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht.2.le)).trans_lt huR
  have h := abs_squaredDistance_hess_sub_inner_le_of_sectional_unique
    g hEnorm p u huniq hsmallu hcurv Y
  rw [huexp] at h
  exact h

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

end

section
/-!
# Squared-distance Hessian below the intrinsic injectivity radius

A thin adapter from the actual framed intrinsic injectivity radius to the
metric-length tangent-ball hypothesis of the existing distance Hessian theorem.
The normal frame and exponential-map agreement are imported from the pinned
DifferentialGeometry API; no model-norm injectivity radius is substituted.
Completeness and the actual metric-norm compatibility remain explicit.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- On a complete connected Riemannian manifold, sectional curvature control
below the actual intrinsic injectivity radius gives the squared-distance
Hessian estimate on the same ball, including its center. -/
theorem abs_squaredDistance_hess_sub_inner_le_of_intrinsicInjRadius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {K R : ℝ} (hR : 0 < R)
    (hinjR : ENNReal.ofReal R <
      NormalCoordinates.intrinsicInjRadius (I := I) g hEnorm p)
    (hsmall : K ^ 2 * R ^ 2 < Real.pi ^ 2 / 4)
    (hsec : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g z v w| ≤ K ^ 2)
    (q : M) (hq : (riemannianEDist I p q).toReal < R)
    (Y : TangentSpace I q) :
    |hessFun (I := I) g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2)
        q Y Y - g.inner q Y Y| ≤
      (K ^ 2 * (riemannianEDist I p q).toReal ^ 2) * g.inner q Y Y := by
  have hinj := NormalCoordinates.injOn_expMap_ball_of_intrinsicInjRadius
    (I := I) g hEnorm p hinjR
  rw [expMap_eq_expMapIntrinsic (I := I) g hEnorm p] at hinj
  have hsmall' : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2 := by
    nlinarith [hsmall]
  exact abs_squaredDistance_hess_sub_inner_le_on_intrinsic_ball
    g hEnorm p hR hsmall' hinj hsec q hq Y

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
end
