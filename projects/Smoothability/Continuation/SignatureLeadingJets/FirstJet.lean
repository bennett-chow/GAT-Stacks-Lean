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

/-- The actual weighted radial section has zero first covariant derivative at its center. -/
theorem radialHeatLeadingSection_nabla_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X : TangentSpace I p) :
    (LeviCivita g).alternating k (radialHeatLeadingSection g p a) p X = 0 := by
  let f : M → ℝ := fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹
  let A := radialTransportAlternatingSection g p a
  let D := (LeviCivita g).alternating k
  have hf := (contMDiffAt_normalJacobian_inv_sqrt_centre g p).mdifferentiableAt (by simp)
  have hA := (radialTransportAlternatingSection_contMDiffAt g p a).mdifferentiableAt (by simp)
  have h := congrArg (fun L : TangentSpace I p →L[ℝ] (TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) => L X)
    (D.isCovariantDerivativeOnUniv.leibniz hA hf)
  change D (fun y => f y • A y) p X =
    f p • D A p X + mvfderiv I f p X • A p at h
  rw [radialTransportAlternatingSection_nabla_center_zero] at h
  have hdf : mvfderiv I f p = 0 := mvfderiv_normalJacobian_inv_sqrt_centre g p
  rw [hdf, zero_apply, smul_zero, zero_smul, add_zero] at h
  exact h

end IndexTheory
