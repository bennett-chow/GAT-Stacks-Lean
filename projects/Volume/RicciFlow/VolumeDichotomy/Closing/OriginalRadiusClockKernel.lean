/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalClockFootpointKernel
import RicciFlow.VolumeDichotomy.ClosedUniformTubeOnChartRadiusSuperlevel
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTimewise

/-! # Prescribed original kernels localize short clocks on the stable radius superlevel -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry MeasureTheory
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual uniform original-radius tube supplies the kernel localization
constant before every comparison chart and center. At a common earlier base,
the original backward laws of a short native clock segment remain close. -/
private theorem original_radius_short_clock_common_past_kernel_bound
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let A := P.original_strict_past_setting full cc
    let S := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∃ C > 0, ∀ {b l : ℝ}, b < 0 → 0 < l → ∃ r > 0,
      ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full cc (σ ∘ κ) = P.originalSelectedSmoothLocus full cc σ)
      (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (x : K.lim.Carrier) (t : K.lim.times),
      (t : ℝ) ≤ b → ENNReal.ofReal l < P.originalAncientChartRadius σ K t x →
      let z := K.lim.toSpaceTime (x, t)
      ∃ reg : z ∈ (P.originalOpenPairs none).flow.regularPart,
        ∀ (y : (P.originalOpenPairs none).flow.regularPart) (order : y.val.time ≤ z.time),
        S.SurvivesTo ⟨z, reg⟩ y.val.time y → (z.time : ℝ) - y.val.time < r^2 →
        ∀ (a : (P.originalOpenPairs none).times) (hay : a ≤ y.val.time),
          wassersteinOnePrimal
            ((P.originalOpenPairs none).flow.kernelProbability a z.time (hay.trans order) z.point)
            ((P.originalOpenPairs none).flow.kernelProbability a y.val.time hay y.val.point) ≤
              ENNReal.ofReal (C * Real.sqrt ((z.time : ℝ) - y.val.time)) := by
  intro cc A S
  obtain ⟨C, cp, estimate⟩ := Closing.exists_common_past_kernel_bound_of_open_unscathed_tube
    (bamlerHn (Module.finrank ℝ E))
  refine ⟨C, cp, ?_⟩
  intro b l bh hl
  obtain ⟨r, positive, tubes⟩ := P.uniform_full_tube_on_original_chart_radius_superlevel
    hdim full pole conc h17 hthree hε good W anchor bh hl
  refine ⟨r, positive, ?_⟩
  intro σ mono stable K x t tb high z
  obtain ⟨reg, _, safe, curv⟩ := tubes σ mono stable K x t tb high
  refine ⟨reg, ?_⟩
  intro y order path small a hay
  have left : ∀ t ∈ (P.originalOpenPairs none).times,
      ∃ s ∈ (P.originalOpenPairs none).times, s < t := by
    intro v hv
    have negative : v < 0 := (P.originalOpenPairs_times full none).le hv
    refine ⟨v-1, (P.originalOpenPairs_times full none).ge ?_, by linarith⟩
    change v - 1 < 0
    linarith
  exact estimate (P.originalOpenPairs none).flow (A.ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
    (A.regularPartsCompatible' none) left (A.hConcentrated none)
    (A.isAlmostAlwaysIntrinsic none) ⟨z, reg⟩ y positive order path small safe curv a hay

/-- Either sign of a short native clock has the SAME original common-past
kernel bound. Both endpoints are actual high-radius original chart points;
the later endpoint supplies the genuine bounded-curvature tube. -/
theorem original_radius_signed_clock_common_past_kernel_bound
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let A := P.original_strict_past_setting full cc
    let S := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∃ C > 0, ∀ {b l : ℝ}, b < 0 → 0 < l → ∃ r > 0,
      ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full cc (σ ∘ κ) = P.originalSelectedSmoothLocus full cc σ)
      (K₁ K₂ : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (x₁ : K₁.lim.Carrier) (t₁ : K₁.lim.times)
      (x₂ : K₂.lim.Carrier) (t₂ : K₂.lim.times),
      (t₁ : ℝ) ≤ b → ENNReal.ofReal l < P.originalAncientChartRadius σ K₁ t₁ x₁ →
      (t₂ : ℝ) ≤ b → ENNReal.ofReal l < P.originalAncientChartRadius σ K₂ t₂ x₂ →
      let z₁ := K₁.lim.toSpaceTime (x₁, t₁)
      let z₂ := K₂.lim.toSpaceTime (x₂, t₂)
      ∃ reg₁ : z₁ ∈ (P.originalOpenPairs none).flow.regularPart,
        ∃ reg₂ : z₂ ∈ (P.originalOpenPairs none).flow.regularPart,
        S.SurvivesTo ⟨z₁, reg₁⟩ z₂.time ⟨z₂, reg₂⟩ →
        S.SurvivesTo ⟨z₂, reg₂⟩ z₁.time ⟨z₁, reg₁⟩ →
        |(z₁.time : ℝ) - z₂.time| < r^2 →
        ∀ (a : (P.originalOpenPairs none).times) (ha₁ : a ≤ z₁.time) (ha₂ : a ≤ z₂.time),
          wassersteinOnePrimal
            ((P.originalOpenPairs none).flow.kernelProbability a z₁.time ha₁ z₁.point)
            ((P.originalOpenPairs none).flow.kernelProbability a z₂.time ha₂ z₂.point) ≤
              ENNReal.ofReal (C * Real.sqrt |(z₁.time : ℝ) - z₂.time|) := by
  intro cc A S
  obtain ⟨C, cp, allBounds⟩ := P.original_radius_short_clock_common_past_kernel_bound
    hdim full pole conc h17 hthree hε good W anchor
  refine ⟨C, cp, ?_⟩
  intro b l bh hl
  obtain ⟨r, rp, bound⟩ := allBounds bh hl
  refine ⟨r, rp, ?_⟩
  intro σ mono stable K₁ K₂ x₁ t₁ x₂ t₂ before₁ high₁ before₂ high₂ z₁ z₂
  obtain ⟨reg₁, first⟩ := bound σ mono stable K₁ x₁ t₁ before₁ high₁
  obtain ⟨reg₂, second⟩ := bound σ mono stable K₂ x₂ t₂ before₂ high₂
  refine ⟨reg₁, reg₂, ?_⟩
  intro path₁ path₂ small a ha₁ ha₂
  by_cases order : z₂.time ≤ z₁.time
  · have absolute : |(z₁.time : ℝ)-z₂.time| = (z₁.time : ℝ)-z₂.time :=
      abs_of_nonneg (sub_nonneg.mpr order)
    rw [absolute] at small ⊢
    exact first ⟨z₂, reg₂⟩ order path₁ small a ha₂
  · have reverse : z₁.time ≤ z₂.time := le_of_not_ge order
    have absolute : |(z₁.time : ℝ)-z₂.time| = (z₂.time : ℝ)-z₁.time := by
      rw [abs_of_nonpos (sub_nonpos.mpr (show (z₁.time : ℝ) ≤ z₂.time from reverse)), neg_sub]
    rw [absolute] at small ⊢
    rw [wassersteinOnePrimal_comm]
    exact second ⟨z₁, reg₁⟩ reverse path₂ small a ha₁

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
