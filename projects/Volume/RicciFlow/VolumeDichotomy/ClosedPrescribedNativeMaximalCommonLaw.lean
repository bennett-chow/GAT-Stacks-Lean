/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCommonNativeTrajectoryLaw

/-! # The exact prescribed native survivor-law output -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf

/-- Precisely the open-domain, actual-path, two-pushforward output of
`original_common_distinguished_law_on_surviving_native_domain`, at the supplied
sample clocks. This records an independently supplied survivor law and does
not assert global pointwise survival or construct any global map. -/
def HasPrescribedNativeMaximalCommonLaw {I : Set ℝ} (R : MetricFlowPair.{u} I) (n : ℕ)
    {X : Type v} [TopologicalSpace X]
    [ChartedSpace (ℝ × EuclideanSpace ℝ (Fin n)) X]
    (V : (a : R.times) → Opens (SliceManifold R.flow a n))
    (emb : (a : R.times) → V a → X)
    (Z : (x : X) → TangentSpace (coveredSpacetimeModel n) x) (s t : R.times) : Prop :=
  ∃ (U : Opens (V s)) (v : U → V t) (law : Measure U),
    ContMDiff (𝓡 n) (𝓡 n) ∞ v ∧
    (∀ z, z ∈ U ↔ (t : ℝ)-s ∈ maximalIntegralCurveInterval Z (emb s z)) ∧
    (∀ z : U, emb t (v z) = maximalIntegralCurve Z (emb s z.val) ((t : ℝ)-s)) ∧
    law.map (fun z : U => SliceManifold.toSlice s.2 z.val.val) =
      (R.conjugate.probability s : Measure _) ∧
    law.map (fun z : U => SliceManifold.toSlice t.2 (v z).val) =
      (R.conjugate.probability t : Measure _)

end RicciFlow.VolumeDichotomy
