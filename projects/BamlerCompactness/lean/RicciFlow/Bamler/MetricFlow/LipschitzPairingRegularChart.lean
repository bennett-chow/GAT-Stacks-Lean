/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitz
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth

/-!
# The Lipschitz pairing on a regular chart (consumer form for Claim 9.19.1)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.19 (`Lem_HK_regular_weak`), Claim 9.19.1 (TeX l.5208–5228).

`RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing`
(`RicciFlow.Bamler.MetricFlow.RegularChartBarrier`) takes a **pairing hypothesis** on the chart
`φ`: on every slab `[a, b] ⊆ φ.times`, for a continuous barrier subsolution `u` with values in
`[0, 1]`, supported in a fixed compact set and a viscosity heat subsolution, and a nonnegative
classical solution `w` of `□* w = 0`, the pairing `s ↦ ∫ u_s w_s dg_s` is nonincreasing.

`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz` proves that hypothesis, with **one
added premise** placed right after the viscosity premise: `u` is locally Lipschitz in every
chart on the open slab,
`∀ α : φ.Carrier, LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt (𝓡 φ.dim) α).target)
  (fun z => u z.1 ((extChartAt (𝓡 φ.dim) α).symm z.2))`.
It is the headline
`antitoneOn_integral_mul_of_isViscosityHeatSubsolutionOn_of_locallyLipschitz`
(`RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitz`) on the chart: the metric family is
smooth on the closed slab because `φ` carries a Ricci flow on `φ.times`, the model `𝓡 φ.dim`
is boundaryless, and the compact-support premise is turned into vanishing off the compact set.
The barrier premise and the bound `0 ≤ u ≤ 1` are not used.

The example at the end instantiates the statement on an abstract chart, in exactly the shape of
the pairing hypothesis with the added premise.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsBarrierHeatSubsolutionOn
  IsViscosityHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn)
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **The pairing hypothesis of Claim 9.19.1 for chart-Lipschitz subsolutions.** On a regular
chart `φ`, for `a < b` with `[a, b] ⊆ φ.times`, every `u` that is a barrier subsolution,
continuous on `[a, b] × M'` with values in `[0, 1]`, a viscosity heat subsolution, locally
Lipschitz in every chart on `(a, b) × M'`, and supported in a fixed compact set at all times of
`[a, b]`, and every classical solution `w ≥ 0` of `□* w = 0` on `[a, b]`: the pairing
`s ↦ ∫ u_s w_s dg_s` is antitone on `[a, b]`. This is the `hpair` premise of
`RegularChart.exists_mul_measure_image_ball_le_initial_of_pairing` with the chart-Lipschitz
premise added after the viscosity premise. -/
theorem RegularChart.antitoneOn_integral_mul_of_locallyLipschitz {I : Set ℝ}
    {F : MetricFlow.{u} I} (φ : F.RegularChart) :
    ∀ a b : ℝ, a < b → Icc a b ⊆ φ.times → ∀ u w : ℝ → φ.Carrier → ℝ,
      IsBarrierHeatSubsolutionOn φ.metric u a b →
      ContinuousOn (fun z : ℝ × φ.Carrier => u z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) →
      IsViscosityHeatSubsolutionOn φ.metric u a b →
      (∀ α : φ.Carrier,
        LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt (𝓡 φ.dim) α).target)
          (fun z : ℝ × EuclideanSpace ℝ (Fin φ.dim) =>
            u z.1 ((extChartAt (𝓡 φ.dim) α).symm z.2))) →
      (∃ C : Set φ.Carrier, IsCompact C ∧ ∀ s ∈ Icc a b, tsupport (u s) ⊆ C) →
      IsConjugateHeatOn φ.metric a b w → (∀ s ∈ Icc a b, ∀ y, 0 ≤ w s y) →
      AntitoneOn (fun s => ∫ y, u s y * w s y
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) (Icc a b) := by
  intro a b hab hφ u w _ huc _ huv hlip hC hw hw0
  obtain ⟨C, hC, huC⟩ := hC
  exact antitoneOn_integral_mul_of_isViscosityHeatSubsolutionOn_of_locallyLipschitz hab.le
    ((φ.isRicciFlowOn.locallySmooth a (hφ (left_mem_Icc.2 hab.le)) b
      (hφ (right_mem_Icc.2 hab.le)) hab.le).metricFamilySmoothOn hab.le) hC huc
    (fun s hs _ hy => image_eq_zero_of_notMem_tsupport fun h => hy (huC s hs h)) huv hlip hw hw0

/-- The consumer form fits the pairing hypothesis with the added chart-Lipschitz premise: on an
abstract regular chart, the statement is supplied verbatim by
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`. -/
example {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart) :
    ∀ a b : ℝ, a < b → Icc a b ⊆ φ.times → ∀ u w : ℝ → φ.Carrier → ℝ,
      IsBarrierHeatSubsolutionOn φ.metric u a b →
      ContinuousOn (fun z : ℝ × φ.Carrier => u z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, ∀ y, u s y ∈ Icc 0 1) →
      IsViscosityHeatSubsolutionOn φ.metric u a b →
      (∀ α : φ.Carrier,
        LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt (𝓡 φ.dim) α).target)
          (fun z : ℝ × EuclideanSpace ℝ (Fin φ.dim) =>
            u z.1 ((extChartAt (𝓡 φ.dim) α).symm z.2))) →
      (∃ C : Set φ.Carrier, IsCompact C ∧ ∀ s ∈ Icc a b, tsupport (u s) ⊆ C) →
      IsConjugateHeatOn φ.metric a b w → (∀ s ∈ Icc a b, ∀ y, 0 ≤ w s y) →
      AntitoneOn (fun s => ∫ y, u s y * w s y
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) (Icc a b) :=
  RegularChart.antitoneOn_integral_mul_of_locallyLipschitz φ

end Bamler.MetricFlow
