/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartPositiveDensity
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowChartDensity

/-! # Uniform lower density on the prescribed original spacetime charts -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On every compact spacetime subset interior to a native limit chart,
the actual row heat density has one positive lower bound on the original
chart maps, uniformly in both space and time. -/
theorem original_window_actual_density_lower_on_compact {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex (Option.map σ)) ∅)
    (C : Set (ℝ × K.lim.Carrier)) (hC : IsCompact C) (hin : ∀ z ∈ C, z.1 ∈ interior K.lim.times) :
    ∃ m > 0, ∀ᶠ i in atTop, ∀ z ∈ C, ∃ ht : z.1 ∈ (K.chart i).times,
      m ≤ P.sliceKernelDensity z.1 (σ i) ((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val := by
  let R := restrictFamily P.poleRows (Ioo a b) none
  have hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  obtain ⟨m, hm, _, he⟩ := closedRegularChart_eventual_positive_density R hI K.lim _
    (P.original_window_actual_density_converges hbh htimes σ hσ K) C hC hin
  refine ⟨m, hm, ?_⟩
  filter_upwards [he, K.eventually_embedding] with i hi hem z hz
  have ht := hem.1 (interior_subset (hin z hz))
  exact ⟨ht, by simpa only [dite_eq_left ht] using hi z hz⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
