/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPhysicalAtlas
import RicciFlow.VolumeDichotomy.RegularSliceComparisonAcrossCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientActualPair

/-! # Arbitrary prescribed charts through the strict-past smooth convergence locus -/
noncomputable section
open Set MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every prescribed chart meeting the smooth convergence locus gets the
actual compact-mass comparison at that point. All such charts use tails of
one original extraction. Intrinsic regularity implies membership in this
locus only after a separate regularity argument. -/
theorem original_strict_past_compares_every_chart_on_smooth_locus (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E))) :
    let R := P.originalOpenPairs none
    ∃ (hI : ∀ o, (P.originalOpenPairs o).times.OrdConnected)
      (hIn : ∀ o, (P.originalOpenPairs o).times.Nontrivial)
      (hc : RegularPartsCompatible P.originalOpenPairs) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ (φ : R.flow.RegularChart) {t : ℝ} (ht : t ∈ φ.times) (x : φ.Carrier),
        φ.toSpaceTime (x, ⟨t, ht⟩) ∈ smoothSet P.originalOpenComparison ∅ hI hIn hc →
        let τ : R.times := ⟨t, φ.times_subset ht⟩
        let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
        ∃ (c : RegularSliceComparison (φ.metric t) x (fun n => P.metric n t) (P.sliceKernel t)
          (fun B => μ.real (φ.slice ⟨t, ht⟩ '' B))) (o : ℕ), c.seq = fun i => σ (i+o) := by
  intro R
  obtain ⟨hI, hIn, hc, σ, hσ, ι, _, K, cover, _, _, _, _, mass⟩ :=
    P.exists_physical_atlas_on_original_strict_past full hH
  refine ⟨hI, hIn, hc, σ, hσ, ?_⟩
  intro φ t ht x hx τ μ
  obtain ⟨j, y, hy, heq⟩ := cover _ hx
  obtain ⟨o, compare⟩ := mass j
  obtain ⟨c, _, hseq, _, _⟩ := compare t hy ⊤ ⟨y, by trivial⟩
  obtain ⟨c', hseq', _⟩ := c.exists_on_chart_overlap φ (K j).lim ht (interior_subset hy)
    heq.symm μ (fun n => P.metric n t) (P.sliceKernel t)
  exact ⟨c', o, hseq'.trans hseq⟩

/-- At the original regular-slice consumer, the outstanding geometric
coverage assertion suffices. The metric, measure, and all subsequences come
from the prescribed presentation and its single strict-past atlas. -/
theorem original_regular_slice_comparison_of_strict_past_smooth_cover (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (covered : ∀ (hI : ∀ o, (P.originalOpenPairs o).times.OrdConnected)
      (hIn : ∀ o, (P.originalOpenPairs o).times.Nontrivial)
      (hc : RegularPartsCompatible P.originalOpenPairs)
      (φ : (P.originalOpenPairs none).flow.RegularChart) {t : ℝ}
      (ht : t ∈ φ.openTimes) (x : φ.Carrier),
      φ.toSpaceTime (x, ⟨t, ht.1⟩) ∈ smoothSet P.originalOpenComparison ∅ hI hIn hc) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ (φ : (closedLimitStrictPast Q full).RegularChart) {t : ℝ}
        (ht : t ∈ φ.openTimes) (x : φ.Carrier),
        let τ : Q.times := ⟨t, full.ge (show t ≤ h from (φ.times_subset ht.1).le)⟩
        let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
        ∃ (c : RegularSliceComparison (φ.metric t) x (fun n => P.metric n t) (P.sliceKernel t)
          (fun B => μ.real (φ.slice ⟨t, ht.1⟩ '' B))) (o : ℕ), c.seq = fun i => σ (i+o) := by
  obtain ⟨hI, hIn, hc, σ, hσ, compare⟩ :=
    P.original_strict_past_compares_every_chart_on_smooth_locus full hH
  refine ⟨σ, hσ, ?_⟩
  let comparisonOnPair (R : MetricFlowPair (Iio h)) := ∀ (φ : R.flow.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (x : φ.Carrier),
    let τ : R.times := ⟨t, φ.times_subset ht.1⟩
    let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
    ∃ (c : RegularSliceComparison (φ.metric t) x (fun n => P.metric n t) (P.sliceKernel t)
      (fun B => μ.real (φ.slice ⟨t, ht.1⟩ '' B))) (o : ℕ), c.seq = fun i => σ (i+o)
  have base : comparisonOnPair (P.originalOpenPairs none) :=
    fun φ _ ht x => compare φ ht.1 x (covered hI hIn hc φ ht x)
  have target : comparisonOnPair (closedOriginalStrictPastPair Q full) :=
    (P.originalOpenPairs_limit_eq_prescribed full) ▸ base
  exact target

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
