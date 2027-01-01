/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartCompactNashFloor
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianCurveMoment
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianCurveMoment

/-! # A common actual curve-moment bound for prescribed chart poles -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
attribute [local instance] borelOf
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One D controls all original prescribed poles in the chart compact, all
positive ages up to H₀, and all genuine physical backward curves with energy
cap C. No separate Nash, Gaussian or scalar-floor input remains. -/
theorem exists_original_chart_compact_curve_first_moment_bound
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h) (hdim : 2 ≤ Module.finrank ℝ E)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (s : K.lim.times) (A : Set K.lim.Carrier) (hA : IsCompact A)
    {H₀ : ℝ} (hH₀ : 0 < H₀) (C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      ∃ hs : (s : ℝ) ∈ (K.chart i).times, ∀ p ∈ A, ∀ ℓ ∈ Ioc (0 : ℝ) H₀,
        ∀ (γ : ℝ → N), Continuous γ →
        γ 0 = ((K.chart i).slice ⟨s, hs⟩ (K.toCarrier i p)).val →
        ∀ (v : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r)),
        (∀ r ∈ Ico 0 ℓ, HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ r
          ((1 : ℝ →L[ℝ] ℝ).smulRight (v r))) →
        (∀ r ∈ Ioo 0 ℓ, metricScalarAt (P.metric (σ i) ((s : ℝ) - r)) (γ r) +
          (P.metric (σ i) ((s : ℝ) - r)).inner (γ r) (v r) (v r) ≤ C) →
        (∫⁻ y, riemannianEDistOf (P.metric (σ i) ((s : ℝ) - ℓ)) (γ ℓ) y
          ∂conjugateKernelMeasure (P.metric (σ i)) (P.originalKernel (σ i)) s
            ((K.chart i).slice ⟨s, hs⟩ (K.toCarrier i p)).val ((s : ℝ) - ℓ)) ≤
          ENNReal.ofReal (D * Real.sqrt ℓ) := by
  obtain ⟨Y, _, hN⟩ := P.eventually_original_chart_compact_poles_nash_floor
    full hH hterminal σ hσ K s A hA hH₀
  let D₀ := Real.sqrt (64 * max 0
    (Real.log (coarsePairGaussianCoefficient (Module.finrank ℝ E)
      ((Module.finrank ℝ E : ℝ) / 2)) + max C 0 * H₀ / 3 + Y +
      (Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi)))
  refine ⟨D₀ + 1, by dsimp only [D₀]; positivity, ?_⟩
  have hslt : (s : ℝ) < h := (K.lim.times_subset s.2).1
  filter_upwards [hN, hσ.tendsto_atTop.eventually
    (original_eventually_curve_first_moment_on_bounded_window P hdim (H₀ - (s : ℝ)))]
    with i hi hcurve
  obtain ⟨hs, hNi⟩ := hi
  refine ⟨hs, ?_⟩
  intro p hp ℓ hℓ γ hcγ hγ₀ v hγ henergy
  have hb := hcurve s ℓ C H₀ Y hℓ.1 (by linarith only [hℓ.2]) hslt.le hℓ.2
    ((K.chart i).slice ⟨s, hs⟩ (K.toCarrier i p)).val γ hcγ hγ₀ v hγ henergy (hNi p hp ℓ hℓ)
  apply hb.trans
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith : D₀ ≤ D₀ + 1) (Real.sqrt_nonneg ℓ))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
