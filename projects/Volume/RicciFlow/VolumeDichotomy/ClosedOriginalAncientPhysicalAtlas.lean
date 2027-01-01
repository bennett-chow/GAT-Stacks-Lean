/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientTwoPointKernel
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveKernelCore

/-! # Physical metrics, two-point kernels and compact masses on one ancient atlas -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The strict-past smooth-convergence locus has a countable atlas on one
extraction. All ordered chart pairs compare the actual physical two-point
kernels. On every member, all compact masses and a positive kernel core
use the same physical slice maps at every interior time. -/
theorem exists_physical_atlas_on_original_strict_past (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E))) :
    ∃ (hI : ∀ o, (P.originalOpenPairs o).times.OrdConnected)
      (hIn : ∀ o, (P.originalOpenPairs o).times.Nontrivial)
      (hc : RegularPartsCompatible P.originalOpenPairs) (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅),
        (∀ w ∈ smoothSet P.originalOpenComparison ∅ hI hIn hc,
          ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (w.time : ℝ) ∈ interior (K i).lim.times,
            (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = w) ∧
        (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
        (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧ (∀ i, TimewiseTendsto (K i)) ∧
        (∀ i j (x : (K i).lim.Carrier) (y : (K j).lim.Carrier) {s t : ℝ},
          t < s → ∀ (hs : s ∈ (K i).lim.times) (ht : t ∈ interior (K j).lim.times),
          let k := (P.originalOpenPairs none).flow.regularPartHeatKernel
            ((K i).lim.toSpaceTime (x,⟨s,hs⟩)) ((K j).lim.toSpaceTime (y,⟨t,interior_subset ht⟩))
          ∀ η > 0, ∀ᶠ n in atTop, ∃ hs' : s ∈ ((K i).chart n).times,
            ∃ ht' : t ∈ ((K j).chart n).times,
            |heatKernelOverOfLocallySmooth (P.metric (σ n)) ordConnected_Icc
              (P.ricciFlow (σ n)).locallySmooth
              (((K i).chart n).slice ⟨s,hs'⟩ ((K i).toCarrier n x)).val s
              (((K j).chart n).slice ⟨t,ht'⟩ ((K j).toCarrier n y)).val t - k| < η) ∧
        ∀ j, ∃ o : ℕ, ∀ t (ht : t ∈ interior (K j).lim.times),
          ∀ (W : Opens (K j).lim.Carrier) (x : W),
          let R := P.originalOpenPairs none
          let τ : R.times := ⟨t, (K j).lim.times_subset (interior_subset ht)⟩
          let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
          ∃ c : RegularSliceComparison ((K j).lim.metric t) x.val (fun n => P.metric n t)
              (P.sliceKernel t) (fun B => μ.real ((K j).lim.slice ⟨t, interior_subset ht⟩ '' B)),
            c.domain = W ∧ c.seq = (fun n => σ (n+o)) ∧ c.HasPositiveKernelCore ∧
            ∀ n, ∃ hn : t ∈ ((K j).chart (n+o)).times, ∀ y : c.domain,
              c.embed n y =
                (((K j).chart (n+o)).slice ⟨t,hn⟩ ((K j).toCarrier (n+o) y.val)).val := by
  obtain ⟨hI,hIn,hc,σ,hσ,ι,hι,K,cover,trans,kernels,times⟩ :=
    P.exists_common_atlas_on_original_strict_past full hH
  refine ⟨hI,hIn,hc,σ,hσ,ι,hι,K,cover,trans,kernels,times,?_,?_⟩
  · intro i j x y s t hst hs ht
    exact P.original_strict_past_actual_two_point_kernel_converges σ (K i) (K j) (kernels i j)
      x y hst hs ht
  · intro j
    obtain ⟨o, compare⟩ := P.original_strict_past_compact_mass_on_prescribed_maps full hH σ hσ (K j)
    refine ⟨o,?_⟩
    intro t ht W x R τ μ
    obtain ⟨c,hw,hseq,hmaps⟩ := compare t ht W x
    have hacc : IsLeftAccumulationTime R.times t :=
      isLeftAccumulationTime_of_Ioo_subset (a := t-1) (by linarith)
        (fun q hq => (P.originalOpenPairs_times full none).ge (hq.2.trans τ.2.1))
    exact ⟨c,hw,hseq,positive_kernel_core_of_chart_comparison R (K j).lim
      ⟨t, interior_subset ht⟩ hacc x.val c,hmaps⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
