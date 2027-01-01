/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import AmbientMoment
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume
import RicciFlow.Analysis.Complex.ComplexTopFormIntegral

noncomputable section
open Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

local notation "II" => 𝓘(ℝ, E)

/-- The reference volume has a continuous positive density throughout the
chart. The derivative of the inverse chart carries the paired real basis
to a basis at each point, so the metric Gram determinant stays positive. -/
theorem chart_denominator (h : SmoothRiemannianMetric II N) (p : N) :
    let c := chartAt E p
    let ρ := MixedTrace.chartGramDensity h c (complexRealBasis (Module.finBasis ℂ E))
    ContinuousOn ρ c.target ∧ ∀ z ∈ c.target, 0 < ρ z := by
  let c := chartAt E p
  let b := complexRealBasis (Module.finBasis ℂ E)
  refine ⟨MixedTrace.chartGramDensity_continuousOn h c (IsManifold.chart_mem_maximalAtlas p) b, ?_⟩
  intro z hz
  have hc : c.MDifferentiable II II := mdifferentiable_chart p
  let D := mfderiv II II c.symm z
  let u : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective D.toLinearMap (hc.symm.mfderiv_bijective hz)
  have hd : MixedTrace.chartGramDensity h c b z =
      Real.sqrt (MixedTrace.metricGram h (c.symm z) (b.map u)).det := rfl
  change 0 < MixedTrace.chartGramDensity h c b z
  rw [hd]
  exact Real.sqrt_pos.mpr (MixedTrace.metricGram_posDef h (c.symm z) (b.map u)).det_pos

end MMPCheck
end
