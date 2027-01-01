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
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-!
# Sectional bounds and the actual Jacobi speed factor

The exact sectional area factor handles genuine and dependent pairs.
The intrinsic specialization retains the actual squared speed.
Source: Chapter4, l:stationary:radial_hessian_error, V129.
-/

section
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Absolute sectional curvature bounds control the actual curvature quadratic
form with the exact squared-area factor, including linearly dependent inputs. -/
theorem abs_riemannOp_inner_le_sectional_area
    (g : SmoothRiemannianMetric I M) (x : M) {K : ℝ}
    (hsec : ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature (I := I) g x v w| ≤ K)
    (v w : TangentSpace I x) :
    |g.inner x (riemannOp (LeviCivita (I := I) g) x v w w) v| ≤
      K * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hread : metricRm04StandardAt (I := I) g x v w w v =
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w w) v :=
    (DifferentialGeometry.rm04_eq_inner_riem (I := I) g x v w w v).trans
      (g.symm x v _)
  by_cases hLI : LinearIndependent ℝ ![v, w]
  · have harea : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 :=
      sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
    have h := hsec v w hLI
    rw [sectionalCurvature_eq_metricRm04StandardAt_div, hread, abs_div,
      abs_of_pos harea] at h
    exact (div_le_iff₀ harea).mp h
  · have hzero :=
      DifferentialGeometry.Geometry.metricRm04StandardAt_eq_zero_of_not_linearIndependent
        g x v w hLI
    have harea : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 = 0 := by
      have hn := sectionalCurvatureDenominator_nonneg g x v w
      have hnp : ¬ 0 < sectionalCurvatureDenominator g x v w := fun hp =>
        hLI (linearIndependent_pair_of_sectionalCurvatureDenominator_pos g x v w hp)
      exact le_antisymm (le_of_not_gt hnp) hn
    rw [← hread, hzero, abs_zero, harea, mul_zero]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same sectional estimate with the squared-area factor bounded by the
product of the two actual metric lengths squared. -/
theorem abs_riemannOp_inner_le_metric_product
    (g : SmoothRiemannianMetric I M) (x : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature (I := I) g x v w| ≤ K)
    (v w : TangentSpace I x) :
    |g.inner x (riemannOp (LeviCivita (I := I) g) x v w w) v| ≤
      K * (g.inner x v v * g.inner x w w) := by
  apply (abs_riemannOp_inner_le_sectional_area g x hsec v w).trans
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hK

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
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

/-- Sectional curvature bounded by K² along the actual intrinsic geodesic gives
its Jacobi quadratic bound with κ=K²gₚ(u,u). No nonzero-velocity premise or
normalization is needed. -/
theorem intrinsicGeodesic_abs_curvature_le_speedSq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (u : TangentSpace I p) {K t : ℝ}
    (hsec : ∀ v w : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u t),
      LinearIndependent ℝ ![v, w] →
      |sectionalCurvature (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u t) v w| ≤
        K ^ 2)
    (Z : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u t)) :
    let γ := intrinsicGeodesic (I := I) g hEnorm p u
    |g.inner (γ t)
      (riemannOp (LeviCivita (I := I) g) (γ t) Z
        (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) Z| ≤
      (K ^ 2 * g.inner p u u) * g.inner (γ t) Z Z := by
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  have h := abs_riemannOp_inner_le_metric_product g (γ t) (sq_nonneg K) hsec Z
    (curveVelocity (I := I) γ t)
  have hspeed : g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) = g.inner p u u :=
    intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t
  rw [hspeed] at h
  exact h.trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

end
