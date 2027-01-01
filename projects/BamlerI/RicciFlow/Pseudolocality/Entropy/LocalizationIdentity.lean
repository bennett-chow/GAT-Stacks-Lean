/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.LipschitzLocalization
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

/-!
# The actual localized Perelman entropy identity

This is the Revision 48 PSL-ENT-identity contract. The potential is the actual
scalar curvature of the same metric, the dimension is its model dimension, and
the test is the square root of the positive density times the original locally
Lipschitz cutoff. Every displayed density is integrable. The statement is valid
for arbitrary real scale; pseudolocality uses positive backward time.
-/
set_option autoImplicit false
noncomputable section
open Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Entropy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact localized Perelman entropy with actual scalar curvature, metric volume,
normalized log density, and a nonnegative locally Lipschitz compactly supported
cutoff. No PDE, mass normalization, cutoff upper bound or completeness is assumed. -/
theorem integral_localization_identity
    (g : SmoothRiemannianMetric I M) {u η : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 < u x)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (η ∘ (extChartAt I α).symm))
    (hη0 : ∀ x, 0 ≤ η x)
    (hηc : HasCompactSupport η) (τ : ℝ) :
    let n : ℝ := Module.finrank ℝ E
    let a : ℝ := (n / 2) * Real.log (4 * Real.pi * τ)
    let f : M → ℝ := fun x => -Real.log (u x) - a
    let ψ : M → ℝ := fun x => Real.sqrt (u x) * η x
    let A : M → ℝ := fun x => u x * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x) + f x - n)
    let B : M → ℝ := fun x => u x *
      g.inner x (gradientFun g η x) (gradientFun g η x)
    let C : M → ℝ := fun x => u x * Real.negMulLog (η x ^ 2)
    let W : M → ℝ := fun x => 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
      τ * metricScalarAt g x * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - (n + a) * ψ x ^ 2
    Integrable A (riemannianVolumeMeasure I M g) ∧
    Integrable B (riemannianVolumeMeasure I M g) ∧
    Integrable C (riemannianVolumeMeasure I M g) ∧
    Integrable W (riemannianVolumeMeasure I M g) ∧
    (∫ x, W x ∂riemannianVolumeMeasure I M g) =
      (∫ x, A x ∂riemannianVolumeMeasure I M g) +
        4 * τ * (∫ x, B x ∂riemannianVolumeMeasure I M g) +
        ∫ x, C x ∂riemannianVolumeMeasure I M g :=
  RicciFlow.Analysis.Entropy.integral_entropy_density_localization_perelman
    g hu hu0 hη hη0 hηc (metricScalar_smooth g).continuous τ

end RicciFlow.Pseudolocality.Entropy
