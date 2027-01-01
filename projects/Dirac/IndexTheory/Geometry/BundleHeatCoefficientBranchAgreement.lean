import IndexTheory.Geometry.BundleHeatCoefficientRadialAgreement
import IndexTheory.Analysis.BundleHeatCoefficientNaturality
import DifferentialGeometry.Geometry.Comparison.Volume.NormalJacobianCompatibility

/-! # Actual inverse-branch coefficients recover the radial coefficient germs -/
noncomputable section

open Bundle Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]


variable {g : SmoothRiemannianMetric I M} {p : M}
    (T : ∀ q : M, (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))

    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)


private abbrev coefficientsInFrame
    (g : SmoothRiemannianMetric I M) (p : M)
    (T : ∀ q : M, (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (q : M) :=
  bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) Φ Ψ J T a k q

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable {hEnorm : IsMetricNorm g}
  (B : ExponentialInverseBranch g hEnorm p)



/-- The coefficient recursion on an actual inverse exponential branch, with
its actual normalized metric density, agrees near the center with the original
radial two-form coefficients when the transported frame has its radial germ. -/
theorem bundleHeatCoefficientInCoordinates_branch_eventuallyEq
    (hB0 : (0 : E) ∈ B.hom.source)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p a q)
    (k : ℕ) :
    ∀ᶠ q in 𝓝 p,
      coefficientsInFrame g p T B.hom B.inv
        (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) a k q =
      radialHeatCoefficientSection g p k a q := by
  have hΦ : (B.hom : E → M) =ᶠ[𝓝 (0 : E)] expMap g p := by
    filter_upwards [B.eventuallyEq_expMapDiffeo_zero hB0,
      Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos g p)] with v hv hvr
    rw [hv]
    exact expMapDiffeo_apply_eq g p (mem_expMapDiffeo_source_of_norm_lt_radius g p
      (by simpa using hvr))
  exact bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient g p T
    B.hom B.inv (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) hΦ
    (B.inv_eventuallyEq_normalChartAt_centre hB0)
    (B.paramDensity_ratio_eventuallyEq_normalJacobian_zero hB0) hT a k

end IndexTheory
