/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Compact actual Laplacian energy from the Hessian trace inequality -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact Laplacian-square integral is at most the dimension times
the intrinsic Hessian-square integral. Both integrability statements are explicit. -/
theorem compact_laplacian_square_le_hessian_energy
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {K : Set M} (hK : IsCompact K) :
    IntegrableOn (fun x => (laplacian (LeviCivita g) g u x) ^ 2) K
      (riemannianVolumeMeasure I M g) ∧
    IntegrableOn (fun x => chartHessFrobeniusSq g u x) K
      (riemannianVolumeMeasure I M g) ∧
    (∫ x in K, (laplacian (LeviCivita g) g u x) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      (Module.finrank ℝ E : ℝ) *
      ∫ x in K, chartHessFrobeniusSq g u x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hH : Continuous (fun x => chartHessFrobeniusSq g u x) :=
    (normSq0S_cont g (leviHessSec g u hu)).congr (fun x => hessSec_normSq g hu x)
  have hiH : IntegrableOn (fun x => chartHessFrobeniusSq g u x) K μ :=
    hH.continuousOn.integrableOn_compact hK
  have hiL : IntegrableOn (fun x => (laplacian (LeviCivita g) g u x) ^ 2) K μ :=
    ((contMDiff_laplacian_leviCivita g hu).continuous.pow 2).continuousOn.integrableOn_compact hK
  refine ⟨hiL, hiH, ?_⟩
  rw [← integral_const_mul]
  apply setIntegral_mono_on hiL (hiH.const_mul _) hK.measurableSet
  intro x _
  have hh := laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g hu x
  rwa [← laplacian_levi_eq g hu x] at hh

end RicciFlow.Analysis.Parabolic
