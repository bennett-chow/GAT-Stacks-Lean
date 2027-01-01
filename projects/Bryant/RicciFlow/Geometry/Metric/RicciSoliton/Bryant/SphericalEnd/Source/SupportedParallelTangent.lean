/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PositiveRadiusRegularSlices
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalRegularTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RepresentativeSequence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRepresentativeCurvature
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow

/-! # Original closed-flow radius charts and a nonconstant global height on one tangent -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature Bamler.SmoothFlow
open scoped Topology NNReal ENNReal Manifold
namespace BryantBlueprint
open SphericalEnd
universe u
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    {s : P.times} {p : P.flow.Slice s} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Properties of the same entire time slices, the same regular set and the same
nonconstant height. The full-measure exceptional set of times is independent of the pole. -/
def DenseParallelSlices (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (E : ℝ) : Prop :=
  ∀ᵐ t : ℝ, t < 0 → ∀ h : t ∈ V.times,
    HasNonconstantRegularParallelHeight V.flow ⟨t, h⟩ E ∧
      let U := {y : V.flow.Slice ⟨t, h⟩ | V.flow.IsRegularPoint ⟨⟨t, h⟩, y⟩}
      Dense U ∧ ∀ (r : V.times) (x : V.flow.Slice r) (hr : (⟨t, h⟩ : V.times) < r),
        ∀ᵐ y ∂(V.flow.kernel ⟨t, h⟩ r hr.le x), y ∈ U

/-- An almost-everywhere isometric replacement retaining the vertex remains a tangent of the
very same marked source at infinity. -/
theorem isTangentFlowAtInfinity_of_vertex_isometry
    {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (hq : P.IsTangentFlowAtInfinity s p Q)
    (e : Q.AEIsometry V) (he : 0 ∈ e.times) : P.IsTangentFlowAtInfinity s p V := by
  obtain ⟨l, hl, hz, h⟩ := MetricFlowPair.isTangentFlowAtInfinity_iff.mp hq
  exact MetricFlowPair.isTangentFlowAtInfinity_iff.mpr ⟨l, hl, hz, h.of_aeIsometry e he⟩

/-- Select the complete supported representative and its original marked approximating flows.
The height is still obtained on this very representative using the same source and pole. -/
theorem EntropyFlatTangent.exists_supported_dense_parallel_tangent (A : EntropyFlatTangent S Q)
    (hq : P.IsTangentFlowAtInfinity s p Q) {E : ℝ}
    (hall : ∀ V : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity s p V →
      ∀ᵐ t : ℝ, t < 0 → ∀ h : t ∈ V.times, HasNonconstantRegularParallelHeight V.flow ⟨t, h⟩ E) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)), 0 ∈ e.times ∧
      let V := ofConjugateHeatFlowSupport μ
      P.IsTangentFlowAtInfinity s p V ∧ V.flow.IsFutureContinuous ∧
        V.flow.IsHConcentrated (bamlerHn 4) ∧ DenseParallelSlices V E ∧
        ∃ (A' : EntropyFlatTangent S V), A'.entropy = A.entropy ∧
          ∃ (B : PhysicalSourceSlabs A'.toPhysicalTangentSequence)
            (q : V.flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) (D : B.RadiusAtlas q),
            D.HasFullKernelMeasure := by
  obtain ⟨F, μ, e, he, hf, hc, A', hA, B, q, D, hD⟩ := A.exists_full_kernel_measure_radiusAtlas
  have hv := isTangentFlowAtInfinity_of_vertex_isometry hq e he
  refine ⟨F, μ, e, he, hv, hf, hc, ?_, A', hA, B, q, D, hD⟩
  filter_upwards [hall _ hv, D.ae_dense_regular_slices hD] with t hp hr hn htime
  exact ⟨hp hn htime, hr htime hn⟩

end BryantBlueprint
