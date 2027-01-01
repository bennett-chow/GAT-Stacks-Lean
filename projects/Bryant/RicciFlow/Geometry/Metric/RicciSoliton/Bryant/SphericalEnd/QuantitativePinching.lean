/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.IntrinsicPinching
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.ScalarLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PowerPinching

/-! # Half-power cylindrical pinching before choosing a round marking

The cylinder curvature limits initialize the elliptic Brendle tensor estimate.
The radial Codazzi equation provides its source bound. No limit of the marked
level metrics enters this estimate. The tensor and barrier follow Brendle and
Zhao–Zhu, with the scalar limits from Bamler–Chow–Deng–Ma–Zhang.
-/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}

/-- The three intrinsic cylindrical limits and curvature derivative bounds give
an integrable error of order three halves for the tangential Ricci isotropy. -/
theorem brendleDeviation_half_power_of_cylindrical_curvature (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hf : C.CompactTailBands) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) :
    ∃ J ≥ 0, ∀ᶠ y in comap (f : M → ℝ) atTop,
      √(normSq0S g y 2 (brendleDeviation g f y)) ≤ J * (f y) ^ (-(3 / 2 : ℝ)) := by
  have hleading := C.scalar_leading_of_cylindrical_curvature hs.soliton hR
    (Eventually.of_forall fun x => hs.scalar_pos (C.chart x)) hlap hric
  have hscale : Tendsto (fun y => f y * metricScalarAt g y) (comap (f : M → ℝ) atTop)
      (𝓝 (3 / 2 : ℝ)) := by
    apply C.tendsto_of_chart
    apply hleading.congr'
    filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
    rw [C.potential_eq x ((C.source_iff x).mpr hx)]
  have hlim := hs.brendleDeviation_initial_of_cylindrical_curvature hscale
    (C.tendsto_of_chart (u := metricScalarAt g) hR)
    (C.tendsto_of_chart (u := fun y => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ y /
      metricScalarAt g y ^ 2) hlap)
    (C.tendsto_of_chart (u := fun y => normSq0S g y 2 (metricRicciAt g y) /
      metricScalarAt g y ^ 2) hric)
  have hsource := hc.normalSourceDecay_half C hs.toSteadySolitonEquations
  have h := hsource.brendleDeviation_decay_of_pinching C hs hc hleading hlim hf
    (by norm_num) (by norm_num)
  convert h using 3
  norm_num

end BryantBlueprint.NormalEndChart
