/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalExtractedSmoothLocusTransport
import RicciFlow.VolumeDichotomy.ClosedOriginalHighRadiusSliceClosure

/-! # Positive atlas radii give smooth points on the very same extracted presentation -/

noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A smooth witness on the flattened original sequence gives a witness
on the extracted closed presentation, with identical closed rows. -/
alias original_subsequence_smooth_of_selected := originalSelectedSmoothLocus_mem_subsequence

/-- Every positive physical chart-radius limsup gives smoothness on this
stable presentation. This is the smooth locus used by the native ordinary
slice-volume comparison on its extracted rows. -/
theorem original_subsequence_smooth_of_positive_atlas_radius
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) (p : K.lim.Carrier) (ht : τ.val ∈ K.lim.times)
    (pos : 0 < P.originalAncientChartRadius σ K τ p) :
    let z : (Q.restrict (Iio_subset_Iic_self (a := h))).flow.SpaceTime :=
      K.lim.toSpaceTime (p, ⟨τ, ht⟩)
    z ∈ (P.subsequence σ hσ.tendsto_atTop).originalOpenSmoothLocus full hH := by
  intro z
  obtain ⟨r,_,hr,small⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
  have h := P.original_smooth_locus_contains_high_radius_slice_closure full hH hpole σ hσ stable τ
    (ENNReal.ofReal_pos.mp hr)
  have hz : z ∈ P.originalSelectedSmoothLocus full hH σ :=
    h (subset_closure ⟨K, p, ht, rfl, small⟩)
  exact P.originalSelectedSmoothLocus_mem_subsequence full hH σ hσ z hz

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
