import Continuation.SignatureAlternatingHessian.All
import Continuation.SignatureJacobianHessian.All
import Continuation.SignatureNormalDensity.Leading
import Continuation.SignatureScalarProduct.LaplacianProduct
import Continuation.SignatureCurvaturePotential.All

/-! Center jets of the original Jacobian-weighted radial leading section. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The full second covariant jet of the leading radial section. The curvature
term is antisymmetric and the normal-Jacobian contribution is the Ricci term. -/
theorem radialHeatLeadingSection_hessian_center
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y : TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialHeatLeadingSection g p a) p X Y =
      (1 / 2 : ℝ) • riemannOp ((LeviCivita g).alternating k) p X Y a +
        ((1 / 6 : ℝ) * ricciTensor g p X Y) • a := by
  let f : M → ℝ := fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p :=
    (contMDiffAt_normalJacobian_inv_sqrt_centre g p).of_le (by norm_num)
  have hσ := (radialTransportAlternatingSection_contMDiffAt g p a).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)
  change ((LeviCivita g).alternating k).hessian (LeviCivita g)
    (fun y => f y • radialTransportAlternatingSection g p a y) p X Y = _
  rw [CovariantDerivative.hessian_smul _ _ hf hσ,
    radialTransportAlternatingSection_hessian_center_eq_half_curvature,
    radialTransportAlternatingSection_nabla_center_zero,
    radialTransportAlternatingSection_nabla_center_zero,
    radialTransportAlternatingSection_center,
    CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf]
  have hf0 : f p = 1 := by
    simp only [f, normalChartAt_centre, normalJacobian_inv_sqrt_zero]
  have hh := congrArg (fun B => B X Y)
    (abstractHessian_normalJacobian_inv_sqrt_centre g p)
  change cotangentCov (LeviCivita g) (mvfderiv I f) p X Y =
    (1 / 6 : ℝ) * ricciTensor g p X Y at hh
  rw [hf0, hh]
  simp only [one_smul, smul_zero, add_zero]


end IndexTheory
