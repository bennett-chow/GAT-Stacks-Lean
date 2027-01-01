/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-! # Terminal smooth-volume bounds give actual finite chart measures

The native sliceVolume is a packing content, not a measure. Its checked
one-chart domination transfers the bound to the literal Riemannian volume
measure on an open chart region. The same target set S is retained, so the
original terminal smoothSet/P-star restriction cannot be silently removed.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u

/-- Apply the terminal smooth-volume content bound to an actual open chart
region. This supplies local finiteness for the volume capacity theorem. -/
theorem splittingTrajectory_chart_volume_finite_of_slice_bound
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (𝓢 : RicciFlowSpacetime I X)
    {φ : SpacetimeChart I X 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    {t : ℝ} (ht : t ∈ φ.times) {U : Set φ.Carrier} (hU : IsOpen U)
    {S : Set X} (hUS : 𝓢.chartSliceImage φ t U ⊆ S)
    {V : ℝ} (hvol : 𝓢.sliceVolume t S ≤ ENNReal.ofReal V) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U ≤ ENNReal.ofReal V ∧
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U < ⊤ := by
  have hle := (𝓢.le_sliceVolume hφ ht hU hUS).trans hvol
  exact ⟨hle, hle.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.VolumeDichotomy.Closing
