/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CoefficientRegularity
import RicciFlow.Geometry.Bundle.TraceRegularity
import DifferentialGeometry.Geometry.Curvature.ScalarTrace

/-! Joint smoothness of the actual scalar curvature through closed flow endpoints. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- Taking the intrinsic trace of the Ricci endomorphism gives smooth
scalar curvature on the original time domain, including its endpoints. -/
theorem metricScalar_jointContMDiffOn_of_flow
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : M × ℝ => metricScalarAt (g q.2) q.1) (univ ×ˢ S) := by
  have h := (ricciSharp_jointContMDiffOn_of_flow g hS hg hflow).trace_bundle
  simpa only [metricScalar_eq_trace_ricciSharp] using h

end RicciFlow.Geometry.Flow
