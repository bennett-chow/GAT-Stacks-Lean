import IndexTheory.Connection.HessianScalarProduct
import IndexTheory.Connection.RadialAlternatingJet
import IndexTheory.Geometry.TwoFormCurvaturePotential
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundle
import DifferentialGeometry.Geometry.Comparison.Volume.NormalJacobianLaplacian

/-! # The Jacobian-weighted leading radial section

The section `J⁻¹/² τ a` is the leading transport coefficient in normal coordinates.
Its connection Laplacian at the center is computed from the actual radial transport
and normal Jacobian. These local identities do not assert a heat kernel or remainder.
-/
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

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The leading radial section, with its canonical normal-Jacobian weight. -/
def radialHeatLeadingSection (g : SmoothRiemannianMetric I M) (p : M)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
    radialTransportAlternatingSection g p a y

@[simp] theorem radialHeatLeadingSection_center
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialHeatLeadingSection g p a p = a := by
  simp only [radialHeatLeadingSection, normalChartAt_centre,
    normalJacobian_inv_sqrt_zero, radialTransportAlternatingSection_center, one_smul]

/-- Local smoothness at the center; no smoothness of the zero extension at the
boundary of the radial domain is asserted. -/
theorem radialHeatLeadingSection_contMDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, radialHeatLeadingSection g p a y⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p :=
  (contMDiffAt_normalJacobian_inv_sqrt_centre g p).smul_section
    (radialTransportAlternatingSection_contMDiffAt g p a)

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

/-- The connection Laplacian of the actual leading radial section at its center,
in every degree and finite dimension. -/
theorem rawBundleConnLap_radialHeatLeadingSection_center
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    rawBundleConnLap g ((LeviCivita g).alternating k)
      (radialHeatLeadingSection g p a) p =
      ((1 / 6 : ℝ) * metricScalarAt g p) • a := by
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g p i p
  have hB : ∀ i j, g.inner p (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) :=
      ⟨(lt_of_le_of_lt (Nat.zero_le i.val) i.isLt).ne'⟩
    exact smoothOrthoFrame_orthonormal_at_center g p i j
  have hscalar := (orthonormal_basis_bilin_trace g p (ricciTensor g p) B hB).trans
    (metric_scalar_at_eq_chart_ricci_sum g p).symm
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
  change ((1 / 6 : ℝ) * ∑ i, ricciTensor g p (B i) (B i)) • a = _
  rw [hscalar]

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
