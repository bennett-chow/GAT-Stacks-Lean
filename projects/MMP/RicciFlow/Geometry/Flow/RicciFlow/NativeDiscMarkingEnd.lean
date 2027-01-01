/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingLip

/-! # Marking the completion from the proper distance limits -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open scoped NNReal

/-- A uniform late distance comparison extends the marking to the
terminal completion, with exactly the original image. -/
def nativeDiscMarkingEndContract : Prop :=
  ∀ {Y W N : Type*} [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace W]
    [CompactSpace (UniformSpace.Completion W)] [MetricSpace N] [CompleteSpace N]
    (i : W → Y) (F : Y → N) (e : ℝ → W → W → ℝ≥0∞) (T L : ℝ),
    Dense (range i) → Continuous F → 0 < L →
    (∀ᶠ t in 𝓝[<] T, ∀ x y, edist (F (i x)) (F (i y)) ≤ ENNReal.ofReal L * e t x y) →
    (∀ x y, Tendsto (fun t => e t x y) (𝓝[<] T) (𝓝 (edist x y))) →
    ∃! H : UniformSpace.Completion W → N,
      LipschitzWith L.toNNReal H ∧ (∀ x : W, H x = F (i x)) ∧ range H = range F

/-- Take the limit one pair at a time, then use compactness
to identify the image of the unique continuous extension. -/
theorem native_disc_marking_end : nativeDiscMarkingEndContract := by
  intro Y W N _ _ _ _ _ _ i F e T L hd hc _ hb ht
  have hl : LipschitzWith L.toNNReal (F ∘ i) := by
    intro x y
    have hm := (ENNReal.continuous_const_mul
      (ENNReal.ofReal_ne_top (r := L))).continuousAt.tendsto.comp (ht x y)
    exact ge_of_tendsto hm (hb.mono fun _ h => h x y)
  obtain ⟨H, hH, htr, hr, hu⟩ := hl.exists_unique_completion_extension_of_compact
  refine ⟨H, ⟨hH, htr, ?_⟩, fun G hG => hu G hG.1.continuous hG.2.1⟩
  rw [hr, range_comp]
  exact Subset.antisymm
    (closure_minimal (image_subset_range F _) (isCompact_range hc).isClosed)
    (hc.range_subset_closure_image_dense hd)

end DifferentialGeometry.PDE.RicciFlow
end
