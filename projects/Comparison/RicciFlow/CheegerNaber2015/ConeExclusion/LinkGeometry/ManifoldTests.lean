/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.InducedSurface

/-! Testing smooth parametrizations of the regular part by squared distances to landmarks. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone.SmoothSurfaceLink
open DifferentialGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation "U" => positiveRegion k Z
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable (S : SmoothSurfaceLink n k Z)
/-- Nearby two-point distance tests in the actual atlas of the regular part. -/
theorem eventually_contMDiffAt_sq_dist (p : U) :
    letI := S.regionAtlas
    ∀ᶠ a in 𝓝 p, ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (fun y => dist y a ^ 2) p := by
  let := S.regionAtlas
  obtain ⟨C, hC⟩ := S.regionCharts p
  let D := C.onOpen U p
  filter_upwards [D.eventually_contDiffAt_sq_dist] with a ha
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ]
  change ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞
    (fun y => dist ((chartAt (Euc n) p).symm y) a ^ 2) ((chartAt (Euc n) p) p)
  rw [hC]
  exact ha.contMDiffAt

/-- Distance-landmark criterion from an arbitrary smooth boundaryless source. -/
theorem contMDiffAt_of_sq_dist {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [NeZero (Module.finrank ℝ (Euc n))]
    {f : M → U} {p : M} (hf : ContinuousAt f p)
    (H : ∀ᶠ a in 𝓝 (f p), ContMDiffAt I 𝓘(ℝ) ∞ (fun y => dist (f y) a ^ 2) p) :
    letI := S.regionAtlas
    ContMDiffAt I (𝓡 n) ∞ f p := by
  let := S.regionAtlas
  obtain ⟨C, hC⟩ := S.regionCharts (f p)
  let D := C.onOpen U (f p)
  rw [contMDiffAt_iff_target]
  refine ⟨hf, ?_⟩
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ]
  let e := extChartAt I p
  have he : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  have hc : ContinuousAt (f ∘ e.symm) (e p) := hf.comp_of_eq (continuousAt_extChartAt_symm p) he
  have ht : ∀ᶠ a in 𝓝 (f p), ContDiffAt ℝ ∞
      (fun y => dist ((f ∘ e.symm) y) a ^ 2) (e p) := by
    filter_upwards [H] with a ha
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] at ha
    exact contMDiffAt_iff_contDiffAt.mp ha
  change ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞
    ((chartAt (Euc n) (f p)) ∘ f ∘ e.symm) (e p)
  rw [hC]
  exact (D.contDiffAt_comp_of_sq_dist hc (congrArg f he) ht).contMDiffAt

/-- The cosine-law chord between nearby angular points is smooth as a squared distance
in the original link atlas. -/
theorem eventually_contMDiffAt_unitChord (z : Z) :
    letI := S.linkAtlas
    ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
      (fun y => dist (unitSection k y) (unitSection k w) ^ 2) z := by
  let := S.regionAtlas
  let := S.linkAtlas
  have H := S.smoothInclusion.continuous.continuousAt.tendsto
    (S.eventually_contMDiffAt_sq_dist (unitSection k z))
  filter_upwards [H] with w hw
  exact hw.comp z (S.smoothInclusion z)

end Metric.SplitCone.SmoothSurfaceLink
