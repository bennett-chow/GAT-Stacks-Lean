/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Operator.Hessian.Basic
import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Regularity and genuine integrability of the actual soliton defect

The squared norm uses the actual Ricci tensor, Hessian, metric and volume.
The test weight can be signed; no Ricci-flow equation is needed on this slice.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual squared Ricci-Hessian soliton defect is smooth on a smooth
metric slice, with arbitrary real scalar coefficient. -/
theorem contMDiff_solitonDefectSq (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
        c • metricTensor0S g x)) := by
  let A := metricRicci g + hessianSec (metricCov g) (metricCov_smooth g) f hf -
    c • metricTensorField g
  apply (normSq0S_smooth g A).congr
  intro x
  have he : metricTensorField g x = metricTensor0S g x := by
    ext v
    rw [metricTensorField_apply, metricTensor0S_apply]
  change normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
        c • metricTensor0S g x) =
    normSq0S g x 2
      (metricRicci g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
        c • metricTensorField g x)
  rw [he, metricRicci_apply]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every continuous signed weight is genuinely integrable against the actual
squared soliton defect on a compact slice. -/
theorem integrable_solitonDefectSq_mul (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    {w : M → ℝ} (hw : Continuous w) :
    Integrable (fun x => normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
        c • metricTensor0S g x) * w x) (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact ((contMDiff_solitonDefectSq g hf c).continuous.mul hw).integrable_of_hasCompactSupport
    (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)

end RicciFlow.Analysis.Entropy
