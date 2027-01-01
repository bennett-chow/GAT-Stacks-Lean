/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitz
import RicciFlow.Analysis.Heat.Evolving.LocalPairingCircleExamples

/-!
# Non-vacuity of the pairing monotonicity for chart-Lipschitz viscosity subsolutions

The headline `antitoneOn_integral_mul_of_isViscosityHeatSubsolutionOn_of_locallyLipschitz` is
instantiated on the punctured flat circle `S¹ ∖ {1/2}` (a boundaryless, Hausdorff, σ-compact,
**non-compact** manifold) with the static flat metric, the non-zero compactly supported smooth
heat subsolution `u_t = e^{-32π² t} bump` of `LocalPairingCircleExamples` and `v = 1`. Every
hypothesis is discharged: the viscosity property from the barrier property of a smooth classical
subsolution, and the chart-Lipschitz property from `locallyLipschitzOn_chart_of_contMDiffOn`.

* `puncturedBump_isViscosityHeatSubsolutionOn`: `u` is a viscosity heat subsolution.
* `puncturedBump_locallyLipschitzOn_chart`: `u` is locally Lipschitz in every chart.
* `puncturedCircle_antitoneOn_of_locallyLipschitz`: the headline on this example; `u` is positive
  at `0` (`LocalPairingCircleExamples.puncturedBump_pos`) and the manifold is not compact
  (`LocalPairingCircleExamples.not_compactSpace_puncturedCircle`).
-/

open Set Filter MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (metricFamilySmoothOn_stationary)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsViscosityHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.LocalPairingCircleExamples
open RicciFlow.Analysis.Heat.Evolving.LocalPairingExamples (isConjugateHeatOn_one)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitzExamples

/-- The bump subsolution of the punctured circle is a viscosity heat subsolution on every slab:
it is a smooth classical subsolution, hence a barrier subsolution. -/
theorem puncturedBump_isViscosityHeatSubsolutionOn (a b : ℝ) :
    IsViscosityHeatSubsolutionOn puncturedMetric puncturedBump a b :=
  (isBarrierHeatSubsolutionOn_of_contMDiffOn puncturedMetric isOpen_univ (subset_univ _)
    (contMDiff_puncturedBump.of_le (by simp)).contMDiffOn
    (fun t _ y => by
      rw [heatOperator_puncturedBump]
      exact heatOperator_circleBump_nonpos t y)).isViscosityHeatSubsolutionOn

/-- The bump subsolution of the punctured circle is locally Lipschitz in every chart on every
open slab. -/
theorem puncturedBump_locallyLipschitzOn_chart (a b : ℝ) (α : puncturedCircle) :
    LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt 𝓘(ℝ, ℝ) α).target)
      (fun z : ℝ × ℝ => puncturedBump z.1 ((extChartAt 𝓘(ℝ, ℝ) α).symm z.2)) :=
  locallyLipschitzOn_chart_of_contMDiffOn
    (contMDiff_puncturedBump.of_le (by simp)).contMDiffOn α

/-- **The Lipschitz pairing lemma on a non-compact manifold, all hypotheses discharged.** On the
punctured flat circle, with the bump subsolution `u` and `v = 1`, `t ↦ ∫ u_t v_t dg_t` is
antitone on `[a, b]`, by
`antitoneOn_integral_mul_of_isViscosityHeatSubsolutionOn_of_locallyLipschitz`. -/
theorem puncturedCircle_antitoneOn_of_locallyLipschitz {a b : ℝ} (hab : a ≤ b) :
    AntitoneOn (fun t => ∫ y, puncturedBump t y * (fun _ _ => (1 : ℝ)) t y
      ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) puncturedCircle (puncturedMetric t)) (Icc a b) :=
  antitoneOn_integral_mul_of_isViscosityHeatSubsolutionOn_of_locallyLipschitz
    (g := puncturedMetric) hab (metricFamilySmoothOn_stationary _ _) isCompact_puncturedSupport
    contMDiff_puncturedBump.continuous.continuousOn
    (fun t _ _ hy => puncturedBump_eq_zero t hy)
    (puncturedBump_isViscosityHeatSubsolutionOn a b)
    (puncturedBump_locallyLipschitzOn_chart a b)
    (isConjugateHeatOn_one _ a b) (fun _ _ _ => zero_le_one)

end RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitzExamples
