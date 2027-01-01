/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasAfterSelection
import RicciFlow.VolumeDichotomy.ClosedOriginalExtractedSmoothLocusTransport
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # A native original atlas whose entire image is the actual smooth locus

The exact image equality from the pinned atlas theorem is retained, so every
point of the resulting covered spacetime has its original smooth witness.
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

/-- The same original-row atlas covers precisely the selected native smooth
locus, and every chart time is open. This retains the reverse image inclusion
needed when a characteristic passes through arbitrary members of the atlas. -/
theorem exists_original_comparison_atlas_with_exact_smooth_image (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ (κ : ℕ → ℕ) (_ : StrictMono κ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map (σ ∘ κ)))
        (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))) ∅),
      (⋃ i, range (K i).lim.toSpaceTime) = P.originalSelectedSmoothLocus full hH σ ∧
      (∀ z ∈ P.originalSelectedSmoothLocus full hH σ,
        ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
          (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) ∧
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
      (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧ (∀ i, IsOpen (K i).lim.times) := by
  let S := P.original_strict_past_setting full hH
  let Sσ := S.comp_strictMono hσ
  obtain ⟨κ, hκ, ι, hι, charts, cover, _, _, _, _, times⟩ :=
    thm921_atlas_of_setting_isOpen Sσ (fun o => S.ordConnected_times (o.map σ))
      (fun o => P.originalOpenPairs_nontrivial full (o.map σ))
      (fun o => S.regularPartsCompatible' (o.map σ)) id strictMono_id
  let K (i : ι) := (charts i).ofMapMap (P := P.originalOpenPairs)
    (C := P.originalOpenComparison) (σ := σ) (ns := κ)
  let S' := S.comp_strictMono (hσ.comp hκ)
  refine ⟨κ, hκ, ι, hι, K, ?_, ?_, fun i j => (K i).transitions_tendsto (K j),
    fun i j => (K i).heatKernelPairTendsto_of_isOpen S' (K j) (times j),
    fun i => (K i).timewise_tendsto S', times⟩
  · ext z
    constructor
    · intro hz
      have old : z ∈ ⋃ i, range (charts i).lim.toSpaceTime := hz
      exact (cover.le old).1
    · intro hz
      obtain ⟨s, hs, sh⟩ := exists_between (show (z.time : ℝ) < h from z.time.2.1)
      have old : z ∈ ⋃ i, range (charts i).lim.toSpaceTime :=
        cover.symm ▸ ⟨hz, s, sh, hs⟩
      exact old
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
