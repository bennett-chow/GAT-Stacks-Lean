/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSmoothDensity
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensitySmoothness
import RicciFlow.VolumeDichotomy.ClosedRegularChartPositiveDensity
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartDensity

/-! # Interior regularity of the physical densities on the full strict-past atlas -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

open Classical in
/-- The distinguished density on an ancient comparison chart is positive and smooth, and
all sufficiently late physical densities are smooth on the same strict interior. -/
theorem original_ancient_chart_smooth_positive_density (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R := P.originalOpenPairs none
    let hI := (P.original_strict_past_setting full hH).ordConnected_times none
    let S := {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}
    let k (i : ℕ) (z : ℝ × K.lim.Carrier) :=
      if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
        (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    (ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ v S ∧ ∀ z ∈ S, 0 < v z) ∧
      ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ (k i) S := by
  intro R hI S k v
  refine ⟨⟨closedRegularChart_density_smooth_on_interior _ _ _, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨m,hm,bound,_⟩ := closedRegularChart_eventual_positive_density R hI K.lim k
      (P.original_strict_past_actual_density_converges full hH σ hσ K) {z}
      isCompact_singleton (by
        intro w hw
        exact (mem_singleton_iff.mp hw) ▸ hz)
    exact hm.trans_le (bound z (mem_singleton z))
  · filter_upwards [K.eventually_embedding] with i he
    let Ri := P.originalOpenPairs (some (σ i))
    let hIt := (P.original_strict_past_setting full hH).ordConnected_times (some (σ i))
    let e (z : ℝ × K.lim.Carrier) : ℝ × (K.chart i).Carrier := (z.1, K.toCarrier i z.2)
    have hmap : MapsTo e S {z | z.1 ∈ interior (K.chart i).times} :=
      fun _ hz => interior_mono he.1 hz
    have hs := closedRegularChart_density_smooth_on_interior hIt Ri.conjugate (K.chart i)
    apply (hs.comp (contMDiff_fst.prodMk (he.2.2.contMDiff.comp contMDiff_snd)).contMDiffOn
      hmap).congr
    intro z hz
    have hi := hmap hz
    have ho : z.1 ∈ (K.chart i).openTimes :=
      ⟨interior_subset hi, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)⟩
    simp only [k, Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left ho.1, id_eq]
    exact (P.original_open_row_chart_kernel_density (σ i) (K.chart i) ho (K.toCarrier i z.2)).symm

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
