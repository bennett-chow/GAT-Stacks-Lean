/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! # Actual core Laplacians and canonical measures under the retained map -/

noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- The exact core metric identity identifies the actual Laplacian of any C2
function on the target neighborhood with its pullback on the original core. -/
theorem laplacian_core_eq_of_pullback_metric
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    (f : V → ℝ) (x : U) (hf : ContMDiffAt J 𝓘(ℝ, ℝ) 2 f (Φ x)) :
    laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) (f ∘ Φ) x =
      laplacian (LeviCivita (G.restrictOpen V)) (G.restrictOpen V) f (Φ x) := by
  simpa only [hmetric] using laplacian_pullbackCross (G.restrictOpen V) Φ hf

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩
/-- Canonical volume agreement uses the same core diffeomorphism and the actual
restricted metrics. The ambient restrictions are included explicitly. -/
theorem volume_core_eq_of_pullback_metric
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
    riemannianVolumeMeasure I U (g.restrictOpen U) =
        Measure.map (Φ.symm : V → U) (riemannianVolumeMeasure J V (G.restrictOpen V)) ∧
    Measure.map (Subtype.val : U → M) (riemannianVolumeMeasure I U (g.restrictOpen U)) =
      (riemannianVolumeMeasure I M g).restrict U ∧
    Measure.map (Subtype.val : V → N) (riemannianVolumeMeasure J V (G.restrictOpen V)) =
      (riemannianVolumeMeasure J N G).restrict V := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  refine ⟨?_, map_riemannianVolumeMeasure_restrictOpen g U,
    map_riemannianVolumeMeasure_restrictOpen G V⟩
  simpa only [hmetric] using riemannianVolumeMeasure_pullback_cross (G.restrictOpen V) Φ
end RicciFlow.Geometry.Metric
