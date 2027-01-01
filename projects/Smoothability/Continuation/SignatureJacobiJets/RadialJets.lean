import Continuation.SignatureJacobiJets.JacobiJets

/-! The original radial field has the expected second and third covariant initial jets. -/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Variation Exponential Geodesic CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem radialJacobiField_second_covariant_derivative_eq_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    covDerivAlong g (radialCurve g p x)
      (fun t => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) t) 0 = 0 :=
  jacobi_second_covariant_derivative_eq_zero g (radialCurve g p x) (radialJacobiField g p x w)
    (isJacobiAt_radialJacobiField_zero g p x w) (radialJacobiField_zero g p x w)

theorem radialJacobiField_third_covariant_derivative
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    covDerivAlong g (radialCurve g p x)
      (fun t => covDerivAlong g (radialCurve g p x)
        (fun s => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) s) t) 0 =
      -riemannOp (LeviCivita g) p w x x := by
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (radialCurve g p x) 0 :=
    radialCurve_contMDiffAt2 g p x 0
      (by simpa only [zero_smul, norm_zero] using expMapC2Radius_pos g p)
  have h := jacobi_third_covariant_derivative_of_eq_zero g (radialCurve g p x)
    (radialJacobiField g p x w) hγ
    ((contMDiffAt_radialJacobiField_zero g p x w).mdifferentiableAt (by simp))
    (radialJacobiField_eventually_isJacobiAt g p x w) (radialJacobiField_zero g p x w)
  have hv : (curveVelocity (radialCurve g p x) 0 : E) = x :=
    Variation.radialCurve_velocity g p (show TangentSpace I p from x)
  have hD0 : (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) 0 : E) = w :=
    covDerivAlong_radialJacobiField_zero g p x w
  rw [hD0, hv, radialCurve_zero] at h
  exact h

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
