/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.EntropySource
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Entropy.PerelmanAbsoluteControl
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Operator.Gradient.SmoothPairing
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Exact integrated entropy source identity -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The actual source and mass integrability establish energy integrability and
its exact source decomposition, with no sign or mass normalization assumption. -/
theorem integral_entropy_source_eq_energy
    (g : SmoothRiemannianMetric I M) {u h : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ)
    (hSi : Integrable (fun x => sliceEntropySource g u τ x * h x)
      (riemannianVolumeMeasure I M g))
    (hMi : Integrable (fun x => u x * h x) (riemannianVolumeMeasure I M g)) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => (g.inner x (gradientFun g f x) (gradientFun g f x) +
      metricScalarAt g x) * u x * h x) μ ∧
    (∫ x, sliceEntropySource g u τ x * h x ∂μ) =
      (∫ x, (g.inner x (gradientFun g f x) (gradientFun g f x) +
        metricScalarAt g x) * u x * h x ∂μ) -
      (Module.finrank ℝ E : ℝ) / (2 * τ) * (∫ x, u x * h x ∂μ) := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let N := (Module.finrank ℝ E : ℝ) / (2 * τ)
  have he (x : M) : sliceEntropySource g u τ x * h x + N * (u x * h x) =
      (g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x) * u x * h x := by
    dsimp only [f]
    rw [potential_grad_sq g (Module.finrank ℝ E) hu hp hτ x]
    dsimp only [sliceEntropySource, N]
    field_simp [(hp x).ne']
    ring
  have hi := (hSi.add (hMi.const_mul N)).congr (Eventually.of_forall he)
  refine ⟨hi, ?_⟩
  have hint := integral_congr_ae (μ := riemannianVolumeMeasure I M g) (Eventually.of_forall he)
  rw [integral_add hSi (hMi.const_mul N), integral_const_mul] at hint
  linarith only [hint]

end RicciFlow.Analysis.Entropy
