/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedHeatBoundary

/-! # The true forward kernel solves the closed-slab heat problem on the cylinder -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler
open Bamler.MetricFlow RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology NNReal Manifold ContDiff ENNReal
universe u
namespace BryantBlueprint.RoundWorldlineChart
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

/-- The true evolution on the supported round model solves the Cauchy problem in
the fixed global marking, with joint continuity up to the initial datum. -/
theorem solves {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (a b : Iio (0 : ℝ)) (hab : a < b) {f : RoundCylinder → ℝ}
    (hf : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ f) (hK : HasCompactSupport f) :
    HeatSolutionOn (fun g => ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ g) cylinderHeatOperator a b f
      (kernelEvolutionIn C.coordinates a f) := by
  let u := kernelEvolutionIn C.coordinates a f
  let d := (b : ℝ) / 2
  have hb₀ : (b : ℝ) < 0 := b.2
  have hbd : (b : ℝ) < d := by dsimp [d]; linarith only [hb₀]
  have hd : d < 0 := by dsimp [d]; linarith only [hb₀]
  have he (t : ℝ) (ht : t ∈ Ioc (a : ℝ) b) :
      ∃ c : ℝ, c < t ∧ t < d ∧ ∃ hcd : c ≤ d,
        DifferentialGeometry.Analysis.Parabolic.IsHeatOn (RealTimeInterval.closed c d hcd)
          (leviCivitaFamily roundHeatMetric) u := by
    obtain ⟨c, hac, hct⟩ := exists_between ht.1
    have htd := ht.2.trans_lt hbd
    exact ⟨c, hct, htd, (hct.trans htd).le, C.interior_heat a hf.continuous hK hac hd _⟩
  refine ⟨?_, kernelEvolutionIn_initial _ _ _, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, _⟩
    rcases ht.1.eq_or_lt with ha | ha
    · change (a : ℝ) = t at ha
      subst t
      obtain ⟨L, _, hL⟩ := C.initial_heat_error hV hI hl hab b.2 hf hK
      exact continuousWithinAt_prod_initial_of_linear_error hf.continuous x
        (kernelEvolutionIn_initial _ _ _ _) (hL a ⟨le_rfl, hab.le⟩)
    · obtain ⟨c, hct, htd, hcd, hh⟩ := he t ⟨ha, ht.2⟩
      have hU : (Icc c d ×ˢ (univ : Set RoundCylinder)) ∈ 𝓝 (t, x) :=
        prod_mem_nhds (Icc_mem_nhds hct htd) univ_mem
      exact ((hh.jointCont (t, x) (show (t, x) ∈ Icc c d ×ˢ univ from
        ⟨⟨hct.le, htd.le⟩, mem_univ x⟩)).continuousAt hU).continuousWithinAt
  · intro t ht
    obtain ⟨c, hct, htd, hcd, hh⟩ := he t ht
    have hn : t < 0 := htd.trans hd
    refine ⟨hh.sliceSmooth t ⟨hct.le, htd.le⟩, ?_⟩
    intro x
    have heq := hh.equation t ⟨hct, htd⟩ x
    change HasDerivAt (fun r => u r x) (laplacian (LeviCivita (roundHeatMetric t))
      (roundHeatMetric t) (u t) x + 0 * _) t at heq
    simpa only [cylinderHeatOperator, dite_eq_left hn, roundHeatMetric_of_neg hn,
      zero_mul, add_zero] using heq.hasDerivWithinAt (s := Icc (a : ℝ) b)

end BryantBlueprint.RoundWorldlineChart
