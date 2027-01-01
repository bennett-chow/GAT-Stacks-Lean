import Continuation.SignatureAlternatingHessian.Curvature

/-! The actual radial alternating Hessian trace and connection Laplacian vanish at the center. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The actual radial alternating extension has zero diagonal Hessian in every degree. -/
theorem radialTransportAlternatingSection_hessian_center_self
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X : TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialTransportAlternatingSection g p a) p X X = 0 := by
  have hz : riemannOp ((LeviCivita g).alternating k) p X X a = 0 := by
    ext v
    have h := congrArg (fun b : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ => b v)
      (riemannOp_swap ((LeviCivita g).alternating k) p X X a)
    change riemannOp ((LeviCivita g).alternating k) p X X a v =
      -riemannOp ((LeviCivita g).alternating k) p X X a v at h
    change riemannOp ((LeviCivita g).alternating k) p X X a v = 0
    linarith
  rw [radialTransportAlternatingSection_hessian_center_eq_half_curvature, hz, smul_zero]

/-- The original raw connection Laplacian of a radial alternating section vanishes at its center. -/
theorem rawBundleConnLap_radialAlternatingSection_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    rawBundleConnLap g ((LeviCivita g).alternating k)
      (radialTransportAlternatingSection g p a) p = 0 := by
  rw [rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g ((LeviCivita g).alternating k)
    inferInstance ((radialTransportAlternatingSection_contMDiffAt g p a).of_le (by simp))]
  simp only [radialTransportAlternatingSection_hessian_center_self, Finset.sum_const_zero]

end DifferentialGeometry.Geometry.Riemannian.Variation
