/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBoundUnconditional
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples

/-!
# Non-vacuity of journal Proposition 9.18

On the shrinking round 2-sphere (`sphereFlow`, the metric flow of `g_t = |t| g₀` over `(-∞, 0)`,
`H₂`-concentrated by journal Theorem 3.36(B), intrinsic, every point regular, identity chart
`sphereChart` of dimension `2`), every hypothesis of Proposition 9.18 holds, and its conclusion
gives `4 · 2 ≤ H₂ = π²/2 + 4`, so `8 ≤ π²/2 + 4`: the chart dimension `2` is at most `H₂/4`.
The hypotheses of the chart theorem `RegularChart.four_mul_dim_le_of_eventually_le` (the
concentration of `ν_{x;s}` near the worldline) are discharged on this flow by
`RegularChart.eventually_le_densityMeasure_of_isHConcentrated`, which is proved for every
`H`-concentrated, almost always intrinsic flow.

The sharpness witness `euclideanFlow` (`H`-concentrated exactly when `4n ≤ H`) has no regular
chart in the repository, so it is not used here.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The north pole of the round 2-sphere. -/
private def northPole : S2 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The time `-1` of the shrinking-sphere flow. -/
private def minusOne : Iio (0 : ℝ) :=
  ⟨-1, by norm_num⟩

/-- `-1` is an interior time of the identity chart's interval `(-∞, 0)`. -/
private theorem sphereChart_times_mem_nhds : sphereChart.times ∈ 𝓝 ((minusOne : ℝ)) :=
  Iio_mem_nhds (by norm_num [minusOne])

/-- **Non-vacuity of the concentration hypothesis**: on the shrinking-sphere flow, the
pulled-back kernel of `x = φ_{-1}(north pole)` concentrates near the north pole as `s ↗ -1`. -/
theorem sphereChart_eventually_le_densityMeasure :
    ∀ V ∈ 𝓝 northPole, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] ((minusOne : ℝ)),
      ENNReal.ofReal (1 - ε) ≤ RicciFlow.Analysis.Heat.BlowUp.densityMeasure sphereChart.metric
        (sphereChart.kernelDensity (sphereChart.toSpaceTime (northPole,
          ⟨minusOne, minusOne.2⟩))) s V :=
  sphereChart.eventually_le_densityMeasure_of_isHConcentrated ordConnected_Iio
    forall_exists_lt_Iio isHConcentrated_sphereFlow isAlmostAlwaysIntrinsic_sphereFlow northPole
    minusOne minusOne.2 sphereChart_times_mem_nhds

/-- **Proposition 9.18 on the shrinking round sphere, chart form**: the identity chart (dimension
`2`) satisfies `4 · 2 ≤ H₂`. -/
theorem four_mul_two_le_bamlerHn_two :
    (4 * 2 : ℝ) ≤ bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := by
  have h := sphereChart.four_mul_dim_le_of_eventually_le ordConnected_Iio forall_exists_lt_Iio
    isHConcentrated_sphereFlow isAlmostAlwaysIntrinsic_sphereFlow northPole minusOne minusOne.2
    sphereChart_times_mem_nhds sphereChart_eventually_le_densityMeasure
  exact h

/-- **Using the conclusion**: Proposition 9.18 on the shrinking round sphere yields the numerical
inequality `8 ≤ π²/2 + 4`, that is `π² ≥ 8`. -/
theorem eight_le_pi_sq_div_two_add_four : (8 : ℝ) ≤ Real.pi ^ 2 / 2 + 4 := by
  have h := four_mul_two_le_bamlerHn_two
  simp only [finrank_euclideanSpace_fin, bamlerHn] at h
  norm_num at h
  exact h

/-- **Proposition 9.18 on the shrinking round sphere, local dimension form**: every point has
`4 dim x ≤ H₂`. -/
theorem four_mul_localDimension_sphereFlow_le (x : sphereFlow.SpaceTime) :
    (4 * sphereFlow.localDimension x : ℝ) ≤
      bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
  four_mul_localDimension_le_of_isHConcentrated ordConnected_Iio forall_exists_lt_Iio
    isHConcentrated_sphereFlow isAlmostAlwaysIntrinsic_sphereFlow
    (regularPart_sphereFlow ▸ mem_univ x)

/-- **The `⌊H/4⌋` corollary on the shrinking round sphere**: the identity chart has dimension at
most `⌊H₂/4⌋`. -/
theorem sphereChart_dim_le_floor :
    sphereChart.dim ≤ ⌊(bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ) / 4⌋₊ :=
  sphereChart.dim_le_floor_of_isHConcentrated ordConnected_Iio forall_exists_lt_Iio
    isHConcentrated_sphereFlow isAlmostAlwaysIntrinsic_sphereFlow northPole minusOne minusOne.2
    sphereChart_times_mem_nhds

end Bamler.MetricFlow

end
