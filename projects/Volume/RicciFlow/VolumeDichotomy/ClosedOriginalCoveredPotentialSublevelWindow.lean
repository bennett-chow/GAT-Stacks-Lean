/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartPotentialSublevelWindow
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential
import RicciFlow.VolumeDichotomy.ClosedEarlierTerminalWindow

/-! # A common earlier terminal window for bounded physical potential -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- One terminal window contains the entire anchored potential sublevel in a
physical time band on every prescribed covered atlas. Its base is strictly
earlier than the band, allowing comparison with nearby fixed-slice footpoints. -/
theorem original_covered_potential_sublevel_in_earlier_terminal_window
    (dim : 2 ≤ Module.finrank ℝ E) (full : Q.times = Iic 0)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice 0)
    (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩) (l cap W : ℝ) :
    ∃ s : Iio (0 : ℝ), (s : ℝ) < l ∧ ∃ D : ℝ≥0, ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      let R := P.originalOpenPairs none
      let A := range fun j => (K j).lim
      let n := Module.finrank ℝ E
      let ord := (P.original_strict_past_setting full hH).ordConnected_times none
      ∀ x : CoveredRegularSpacetime R.flow A n,
        l ≤ CoveredSpacetime.clock x → coveredDistinguishedPotential R ord A n W x ≤ cap →
          let z := (CoveredRegularSpacetime.nativePoint x).val
          (⟨⟨z.time,z.time.2.1⟩,z.point⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
            closedPastPoleCoverWindow Q full p s D := by
  obtain ⟨base,D,original⟩ := P.original_chart_potential_sublevels_in_one_terminal_window
    dim full hH pole p (-l) (cap+W)
  let s : Iio (0 : ℝ) := ⟨min (base : ℝ) (l-1),
    (min_le_left (base : ℝ) (l-1)).trans_lt (show (base : ℝ) < 0 from base.2)⟩
  refine ⟨s,(min_le_right (base : ℝ) (l-1)).trans_lt (by linarith : l-1 < l),D,?_⟩
  intro σ mono ι K R A n ord x lower potential
  apply Closing.closedPastPoleCoverWindow_subset_of_earlier_base Q full p
    (show s ≤ base from min_le_left (base : ℝ) (l-1)) D
  obtain ⟨_,⟨j,rfl⟩,hn,q,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime x
  let φ := (K j).lim
  let t : ℝ := q.1
  have ht : t ∈ interior φ.times := interior_mono (fun _ h => h.1) q.1.property
  have before : t < 0 := (φ.times_subset (interior_subset ht)).1
  change l ≤ t at lower
  apply original σ mono (K j) t ht q.2 ⟨by linarith,before⟩
  rw [SmoothConvergence.pullFun,dite_eq_left (interior_subset ht)]
  change -Real.log (nonterminalDensity ord R.conjugate
    (φ.toSpaceTime (q.2,⟨t,interior_subset ht⟩))) -
    (n : ℝ)/2 * Real.log (4*Real.pi*(0-t))-W ≤ cap at potential
  simpa only [id_eq] using (sub_le_iff_le_add.mp potential)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
