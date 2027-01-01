import IndexTheory.Analysis.AlternatingSobolevInclusion
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.CompactInclusion

/-! # Compact inclusion for alternating tensor Sobolev ranges

The map is the actual tensor H¹-to-L² inclusion restricted to the ranges of
normalized antisymmetrization. Its compactness is supplied by geometric Rellich
compactness on the compact manifold.
-/
noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

variable (g : SmoothRiemannianMetric I M) (k : ℕ)

/-- Geometric Rellich compactness on the alternating tensor ranges. -/
theorem alternatingTensorInclusion_isCompactOperator [NeZero (Module.finrank ℝ E)] :
    IsCompactOperator (alternatingTensorInclusion g k) := by
  have hcompact := tensorH1ComplToTensorL2_isCompactOperator_intrinsic
    (I := I) (M := M) g 0 k
  exact (hcompact.comp_clm (tensorH1AlternatingProjection g k).range.subtypeL).codRestrict
    (fun u => (alternatingTensorInclusion g k u).property)
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (tensorL2AlternatingProjection_isStarProjection g k).isIdempotentElem)

end IndexTheory.Analysis
