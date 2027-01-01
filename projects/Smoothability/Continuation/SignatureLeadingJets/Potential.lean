import Continuation.SignatureLeadingJets.Laplacian

/-! The original two-form curvature potential fixes the leading heat-source sign. -/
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

/-- The local Laplace-type two-form operator applied to its actual leading
radial section. The heat-sign endomorphism is the negative of this curvature
potential, so the first transport source at the center is `s/6 - K`. -/
theorem twoFormLaplacian_radialHeatLeadingSection_center
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    -rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatLeadingSection g p a) p +
      metricTwoFormCurvaturePotential g p (radialHeatLeadingSection g p a p) =
      metricTwoFormCurvaturePotential g p a -
        ((1 / 6 : ℝ) * metricScalarAt g p) • a := by
  rw [rawBundleConnLap_radialHeatLeadingSection_center, radialHeatLeadingSection_center]
  abel

end IndexTheory
