/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CoefficientRegularity
import DifferentialGeometry.Geometry.Curvature.ScalarTrace

/-! Scalar curvature is jointly continuous on the original closed flow slab,
and hence has a uniform bound there. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- Scalar curvature is continuous jointly in space and time, including
one-sided time endpoints of a smooth Ricci flow. -/
theorem metricScalar_continuousOn_of_flow
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) :
    ContinuousOn (fun q : M × ℝ => metricScalarAt (g q.2) q.1) (univ ×ˢ S) := by
  have h := (ricciSharp_jointContMDiffOn_of_flow g hS hg hflow).continuousOn.trace_bundle
  simpa only [metricScalar_eq_trace_ricciSharp] using h

/-- On a compact spatial manifold and compact time set, one constant bounds
scalar curvature for the whole smooth flow. The constant is independent of
any heat solution or initial datum. -/
theorem exists_scalar_bound_of_flow [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hcompact : IsCompact S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ S, ∀ x, |metricScalarAt (g r) x| ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_univ.prod hcompact).bddAbove_image
    (metricScalar_continuousOn_of_flow g hS hg hflow).abs
  refine ⟨max B 0, le_max_right _ _, fun r hr x => ?_⟩
  exact (hB ⟨(x, r), ⟨mem_univ x, hr⟩, rfl⟩).trans (le_max_left _ _)

end RicciFlow.Geometry.Flow
