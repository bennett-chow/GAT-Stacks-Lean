/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # An original ancient atlas after the smooth locus has been selected

The limiting charts cover the locus of the selected sequence. Their source
maps, transition kernels and timewise comparisons are all indexed directly
by one further subsequence of the original closed presentation.
-/

noncomputable section
open Set Filter Function Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- After any selection of original rows, a countable physical atlas covers
the smooth locus of that selection on the original comparison embeddings. -/
theorem exists_original_atlas_covering_selected_locus (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ (κ : ℕ → ℕ) (_ : StrictMono κ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map (σ ∘ κ)))
        (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))) ∅),
      (∀ z ∈ P.originalSelectedSmoothLocus full hH σ,
        ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
          (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) ∧
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
      (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧ ∀ i, TimewiseTendsto (K i) := by
  let S := P.original_strict_past_setting full hH
  let Sσ := S.comp_strictMono hσ
  obtain ⟨κ, hκ, ι, hι, charts, cover, _, _, _, _, times⟩ :=
    thm921_atlas_of_setting_isOpen Sσ (fun o => S.ordConnected_times (o.map σ))
      (fun o => P.originalOpenPairs_nontrivial full (o.map σ))
      (fun o => S.regularPartsCompatible' (o.map σ)) id strictMono_id
  let K (i : ι) := (charts i).ofMapMap (P := P.originalOpenPairs)
    (C := P.originalOpenComparison) (σ := σ) (ns := κ)
  let S' := S.comp_strictMono (hσ.comp hκ)
  refine ⟨κ, hκ, ι, hι, K, ?_, fun i j => (K i).transitions_tendsto (K j),
    fun i j => (K i).heatKernelPairTendsto_of_isOpen S' (K j) (times j),
    fun i => (K i).timewise_tendsto S'⟩
  intro z hz
  obtain ⟨s, hs, sh⟩ := exists_between (show (z.time : ℝ) < h from z.time.2.1)
  have hit : z ∈ ⋃ i, range (charts i).lim.toSpaceTime := cover.symm ▸ ⟨hz, s, sh, hs⟩
  obtain ⟨i, ⟨⟨w, t⟩, e⟩⟩ := mem_iUnion.mp hit
  have et : (t : ℝ) = z.time :=
    congrArg (fun y : (P.originalOpenPairs none).flow.SpaceTime => (y.time : ℝ)) e
  have ht : (z.time : ℝ) ∈ (charts i).lim.times := et ▸ t.2
  refine ⟨i, w, (times i).interior_eq.symm ▸ ht, ?_⟩
  exact (congrArg (fun a => (charts i).lim.toSpaceTime (w, a))
    (show (⟨(z.time : ℝ), ht⟩ : (charts i).lim.times) = t from Subtype.ext et.symm)).trans e

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
