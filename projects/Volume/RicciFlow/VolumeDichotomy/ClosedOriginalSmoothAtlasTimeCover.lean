/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalChartTimeWindows

/-! # Countable interior bands on the original smooth convergence locus -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry
open Bamler.SmoothFlow
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On a single sequence of original closed flows, every point of the
smooth convergence locus belongs to an interior interval compactly contained
in a larger interval of the same chart. The countable family retains all
the transition and heat-kernel comparisons. -/
theorem exists_countable_time_bands_on_original_smooth_locus (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (hab : a < b) (hbh : b ≤ h) :
    ∃ s : ℕ → ℕ, ∃ hs : StrictMono s,
      let D := P.subsequence s hs.tendsto_atTop
      let pairs := restrictFamily D.poleRows (Ioo a b)
      let C := restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)
      (∀ o, (pairs o).times = Ioo a b) ∧
      ∃ (hI : ∀ o, (pairs o).times.OrdConnected) (hIn : ∀ o, (pairs o).times.Nontrivial)
        (hc : RegularPartsCompatible pairs) (σ : ℕ → ℕ), StrictMono σ ∧
        ∃ (ι : Type) (_ : Countable ι) (K : ι → ConvergenceChart (fun o => pairs (o.map σ))
          (C.reindex (Option.map σ)) ∅),
          let A := (k : ι) × OriginalChartTimeWindow (K k).lim h
          Countable A ∧
          (∀ w ∈ smoothSet C ∅ hI hIn hc, ∃ k : A, ∃ y : (K k.1).lim.Carrier,
            ∃ ht : (w.time : ℝ) ∈ (K k.1).lim.times,
              (w.time : ℝ) ∈ Ioo (k.2.left : ℝ) (k.2.right : ℝ) ∧
              (K k.1).lim.toSpaceTime (y, ⟨_,ht⟩) = w) ∧
          (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
          (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧ (∀ i, TimewiseTendsto (K i)) := by
  obtain ⟨s,hs,htimes,hI,hIn,hc,σ,hσ,ι,hι,K,hcover,htrans,hkernel,htime⟩ :=
    P.exists_common_atlas_on_original_window full hH hab hbh
  let : Countable ι := hι
  refine ⟨s,hs,htimes,hI,hIn,hc,σ,hσ,ι,hι,K,inferInstance,?_,htrans,hkernel,htime⟩
  intro w hw
  obtain ⟨i,y,ht,hy⟩ := hcover w hw
  have hlt : (w.time : ℝ) < h := ((htimes none).le w.time.property).2.trans_le hbh
  obtain ⟨v,hv⟩ := exists_originalChartTimeWindow (K i).lim y ht hlt
  exact ⟨⟨i,v⟩,y,interior_subset ht,hv,hy⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
