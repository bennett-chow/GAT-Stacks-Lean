/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointedEntropyRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalNashTimeMeasurability
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # A quantitative original radius bound from a band of Nash entropy -/
noncomputable section
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- One dimensional threshold works at every moving original pole. A lower
bound for the averaged limiting Nash entropy supplies an eventual physical
radius bound independent of that pole at a fixed pole time and bandwidth. -/
theorem exists_original_radius_floor_from_band_nash_entropy
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) (σ : ℕ → ℕ),
      Tendsto σ atTop atTop → ∀ (T : ℕ → ℝ) (x : ℕ → N) {t α β : ℝ},
      Tendsto T atTop (𝓝 t) → α < β → β < t → (∀ᶠ i in atTop, T i ≤ h) →
      ∀ m : ℝ → ℝ,
      (∀ s ∈ Icc α β, Tendsto (fun i => pointedNashEntropy (P.metric (σ i))
        (heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
          (P.ricciFlow (σ i)).locallySmooth) s (T i) (x i)) atTop (𝓝 (m s))) →
      (β - α) * (-ε / 2) ≤ ∫ s in Icc α β, m s →
      ∀ᶠ i in atTop, ENNReal.ofReal (ε * (Real.sqrt (t-β)/2)) ≤ curvatureRadius
        (toSolutionOn (P.metric (σ i)) (closedPoleSlab (P.depth (σ i)) h hh)) (x i) (T i) := by
  obtain ⟨ε, pos, reg⟩ := exists_original_radius_floor_of_pointed_nash_limit E N
  refine ⟨ε, pos, ?_⟩
  intro h L hh Q P σ hσ T x t α β time hαβ before ceiling m limit average
  have mono := (P.original_pointed_nash_limit_monotone_on_band σ hσ T x
    ((time.eventually (Ioi_mem_nhds before)).and ceiling) (fun s : Icc α β => m s)
    (fun s => limit s s.2)).1
  have onBand : MonotoneOn m (Icc α β) := fun s hs b hb le =>
    mono (show (⟨s, hs⟩ : Icc α β) ≤ ⟨b, hb⟩ from le)
  have upper := setIntegral_mono_on (μ := volume) (onBand.integrableOn_isCompact isCompact_Icc)
    (integrableOn_const (C := m β) isCompact_Icc.measure_ne_top) measurableSet_Icc
    (fun s hs => onBand hs (right_mem_Icc.mpr hαβ.le) hs.2)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hαβ.le] at upper
  have high : -ε / 2 ≤ m β := (mul_le_mul_iff_right₀ (sub_pos.mpr hαβ)).mp (average.trans upper)
  exact reg P σ hσ T x time before ceiling high (limit β (right_mem_Icc.mpr hαβ.le))

end RicciFlow.VolumeDichotomy
