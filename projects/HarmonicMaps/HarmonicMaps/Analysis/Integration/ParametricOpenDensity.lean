/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype


/-! # Actual coordinate density on an original open source

The restricted metric and the unchanged actual differential give exactly the
ambient orthonormal Gram density. This identity does not extend a rough map.
-/
noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Restricting the ambient metric to an open source leaves the actual
orthonormal coordinate density unchanged under the inclusion. -/
theorem orthonormalParamDensity_restrictOpen
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    (f : E → U) (b : OrthonormalBasis ι ℝ E) (z : E) :
    orthonormalParamDensity (g.restrictOpen U) f b z =
      orthonormalParamDensity g (fun y => (f y : M)) b z := by
  unfold orthonormalParamDensity
  rw [DifferentialGeometry.mfderiv_subtypeVal_comp]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The actual orthonormal density depends only on the germ of the map. -/
theorem orthonormalParamDensity_congr_of_eventuallyEq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {f f' : E → M}
    (b : OrthonormalBasis ι ℝ E) {z : E} (h : f =ᶠ[𝓝 z] f') :
    orthonormalParamDensity g f b z = orthonormalParamDensity g f' b z := by
  have hd : mfderiv 𝓘(ℝ, E) I f z = mfderiv 𝓘(ℝ, E) I f' z := h.mfderiv_eq
  unfold orthonormalParamDensity
  rw [hd, h.self_of_nhds]

end DifferentialGeometry.Integral.Measure
end
