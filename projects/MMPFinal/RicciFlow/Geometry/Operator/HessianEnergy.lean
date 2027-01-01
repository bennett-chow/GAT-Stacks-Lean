/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GradientNormAcceleration
import RicciFlow.Geometry.Metric.MetricFiberData.HomEvaluation
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Intrinsic Hessian and scalar derivative energies

The actual Hessian tensor norm equals the canonical metric Hom energy of
the gradient derivative. Its trace controls the Laplacian square, and a
bounded gradient controls the gradient of its own squared norm.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- The actual scalar Hessian norm is the canonical metric Hom energy of its gradient derivative. -/
theorem hessian_normSq_eq_covariantGradient_energy
    (g : SmoothRiemannianMetric I M) (X : C^∞⟮I, M; ℝ⟯) (x : M) :
    normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) =
      (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (gradG g X) x).toLinearMap
        ((LeviCivita g).toFun (gradG g X) x).toLinearMap := by
  classical
  let A := ((LeviCivita g).toFun (gradG g X) x).toLinearMap
  let D := (tangentMetricData g x).metric
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g basis hON
  have hp (V : TangentSpace I x) :
      (∑ j, g.inner x V (basis j) * g.inner x V (basis j)) = g.inner x V V := by
    have hr (j) : basis.repr V j = g.inner x V (basis j) := by
      simpa [identityInvMetric, diagonalInvMetric] using
        basis_repr_eq_sum_inv_inner g x basis _ hinv V j
    calc
      _ = ∑ j, basis.repr V j * g.inner x V (basis j) := by simp_rw [hr]
      _ = g.inner x V (∑ j, basis.repr V j • basis j) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := by rw [basis.sum_repr V]
  have hh (v z : TangentSpace I x) :
      hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x (vec2 v z) =
        g.inner x (A v) z := by
    rw [hessianSec_eq_hessTensorAt, hessTensorAt_apply, hessFun_eq_cov_grad g X.contMDiff]
    rfl
  have hn : normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) =
      ∑ i, ∑ j,
        hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x
          (fun a : Fin 2 => if a = 0 then basis i else basis j) *
        hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x
          (fun a : Fin 2 => if a = 0 then basis i else basis j) := by
    simpa [identityInvMetric, diagonalInvMetric, ite_mul, mul_ite] using
      normSq0S_two_eq_coord g x basis _ hinv
        (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)
  have hslot (i j) : (fun a : Fin 2 => if a = 0 then basis i else basis j) =
      vec2 (basis i) (basis j) := rfl
  simp_rw [hslot, hh] at hn
  have hhom : (MetricFiberData.hom D D).inner A A =
      ∑ i, g.inner x (A (basis i)) (A (basis i)) := by
    change (tangentMetricData g x).metric.homFlatLinear D A A =
      ∑ i, D.inner (A (basis i)) (A (basis i))
    simpa [identityInvMetric, diagonalInvMetric, ite_mul] using
      hom_normSq_eq_basis g x basis _ hinv D A
  rw [hn, hhom]
  exact Finset.sum_congr rfl fun i _ => hp (A (basis i))
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- The actual Laplacian square is controlled by dimension times the intrinsic Hessian energy. -/
theorem laplacian_sq_le_dim_mul_hessian_normSq
    (g : SmoothRiemannianMetric I M) (X : C^∞⟮I, M; ℝ⟯) (x : M) :
    (ΔG g X x) ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
      normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) := by
  have h := laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g X.contMDiff x
  have hs := hessSec_normSq g X.contMDiff x
  change normSq0S g x 2
    (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) =
      chartHessFrobeniusSq g X x at hs
  rwa [← hs] at h

/-- A bounded scalar gradient controls the gradient of its squared norm by Hessian energy. -/
theorem normGradSq_gradient_energy_le_hessian_normSq
    (g : SmoothRiemannianMetric I M) (X : C^∞⟮I, M; ℝ⟯) (x : M) {A : ℝ}
    (hX : g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2) :
    g.inner x (gradientFun g (normGradSqFun g X) x)
      (gradientFun g (normGradSqFun g X) x) ≤
    4 * A ^ 2 * normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) := by
  let D := (tangentMetricData g x).metric
  let T := ((LeviCivita g).toFun (gradG g X) x).toLinearMap
  have hp := D.inner_apply_self_le_hom_inner_mul D T (gradG g X x)
  have hn := hessian_normSq_eq_covariantGradient_energy g X x
  have he0 := (MetricFiberData.hom D D).inner_nonneg T
  change g.inner x (T (gradG g X x)) (T (gradG g X x)) ≤
    (MetricFiberData.hom D D).inner T T *
      g.inner x (gradientFun g X x) (gradientFun g X x) at hp
  have hb := hp.trans (mul_le_mul_of_nonneg_left hX he0)
  rw [gradient_normGradSq_eq_two_covariantGradient, g.metric_inner_smul_self, hn]
  change (2 : ℝ) ^ 2 * g.inner x (T (gradG g X x)) (T (gradG g X x)) ≤
    4 * A ^ 2 * (MetricFiberData.hom D D).inner T T
  nlinarith only [hb]
end DifferentialGeometry.Geometry.Operator

