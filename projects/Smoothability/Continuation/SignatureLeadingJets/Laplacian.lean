import Continuation.SignatureLeadingJets.Hessian

/-! The actual leading radial coefficient has connection Laplacian
equal to scalar curvature divided by six. -/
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

/-- The connection Laplacian of the actual leading radial section at its center,
in every degree and finite dimension. -/
theorem rawBundleConnLap_radialHeatLeadingSection_center
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    rawBundleConnLap g ((LeviCivita g).alternating k)
      (radialHeatLeadingSection g p a) p =
      ((1 / 6 : ℝ) * metricScalarAt g p) • a := by
  have hR (X : TangentSpace I p) :
      riemannOp ((LeviCivita g).alternating k) p X X a = 0 := by
    have hs := riemannOp_swap ((LeviCivita g).alternating k) p X X a
    have htwo : (2 : ℝ) • riemannOp ((LeviCivita g).alternating k) p X X a = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hs]
      abel
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  rw [rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g _ inferInstance
    ((radialHeatLeadingSection_contMDiffAt g p a).of_le (by norm_num))]
  simp only [radialHeatLeadingSection_hessian_center, hR, smul_zero, zero_add]
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  rw [sum_ricciTensor_smoothOrthoFrame_eq_metricScalarAt]


end IndexTheory
