/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RescaledCurvature

/-! # Passing quantitative forcing estimates from chart radii to potential levels -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness BryantLaw

namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable (C : NormalEndChart g f)

omit [T3Space M] in
/-- A property holding eventually in Cartesian coordinates holds on a full high
potential superlevel since the chart covers the entire end. -/
theorem high_potential_of_eventually_chart {P : M → Prop}
    (h : ∀ᶠ z in L∞, P (C.chart z)) : ∃ t : ℝ, ∀ x, t ≤ f x → P x := by
  obtain ⟨s, hs⟩ := eventually_on_exterior h
  refine ⟨max s C.start + 1, fun x hx => ?_⟩
  have ht : x ∈ C.chart.target := by
    rw [C.target_eq]
    change C.start < f x
    linarith [le_max_right s C.start]
  let z := C.chart.symm x
  have hz : z ∈ C.chart.source := C.chart.map_target ht
  have hzx : C.chart z = x := C.chart.right_inv ht
  have hf := C.potential_eq z hz
  rw [hzx] at hf
  rw [← hzx]
  exact hs z (by linarith [le_max_left s C.start])

/-- Sharp inverse-potential curvature bound obtained from the zeroth scaled-curvature estimate. -/
theorem ScaledCurvatureEstimates.inverse_potential_on_end (h : C.ScaledCurvatureEstimates) :
    ∃ R ≥ 0, ∃ t : ℝ, ∀ x, t ≤ f x → √(tensorSquare g (metricRm04 g) x) ≤ R / f x := by
  obtain ⟨K, hK, htail⟩ := h 0
  refine ⟨√K, Real.sqrt_nonneg _, C.high_potential_of_eventually_chart ?_⟩
  have ht : Tendsto (norm : Euc 4 → ℝ) L∞ atTop := tendsto_comap
  filter_upwards [htail, ht.eventually_gt_atTop 0, C.eventually_source] with z hz hp hzs
  rw [C.potential_eq z hzs]
  have h := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_div hK] at h
  change √(tensorSquare g (metricRm04 g) (C.chart z)) ≤ √K / √(‖z‖ ^ 2) at h
  rwa [Real.sqrt_sq hp.le] at h

/-- The zeroth scaled-curvature estimate supplies the uniform curvature bound
used by the fixed-width gradient estimate for a correction field. -/
theorem ScaledCurvatureEstimates.uniform_on_end (h : C.ScaledCurvatureEstimates) :
    ∃ R ≥ 0, ∃ t : ℝ, ∀ x, t ≤ f x → √(tensorSquare g (metricRm04 g) x) ≤ R := by
  obtain ⟨K, hK, htail⟩ := h 0
  refine ⟨√K, Real.sqrt_nonneg _, C.high_potential_of_eventually_chart ?_⟩
  have ht : Tendsto (norm : Euc 4 → ℝ) L∞ atTop := tendsto_comap
  filter_upwards [htail, ht.eventually_ge_atTop 1]
    with z hz hone
  apply Real.sqrt_le_sqrt
  have hd : 1 ≤ ‖z‖^2 := by nlinarith only [hone, sq_nonneg (‖z‖-1)]
  exact hz.trans (div_le_self hK hd)

end BryantBlueprint.NormalEndChart
