/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeChartCompactMassOnAnOpenAncientLimit
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRecognition
import RicciFlow.VolumeDichotomy.CMZInteriorSourceConcentration

/-! # The native atlas and actual kernel measures of a based tangent stage -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf

/-- An actual based rescaling contains the whole strict past, and inherits the
same concentration constant on the support of its original point kernel. -/
theorem closedTangentSourcePair_strict_past_and_concentration
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩)
    (c : ℝ≥0) [NeZero c] {H : ℝ≥0} (conc : G.IsHConcentrated H) :
    Iio (0 : ℝ) ⊆ (closedTangentSourcePair G z c).times ∧
      (closedTangentSourcePair G z c).flow.IsHConcentrated H := by
  let scale (_ : ℕ) := c
  let : ∀ n, NeZero (scale n) := fun _ => ‹NeZero c›
  let T := closedTangentSourcePair G z c
  exact ⟨fun _ hs => standardTangentFamily_source_mem_times G z T scale hs 0,
    standardTangentFamily_source_isHConcentrated G z T scale conc 0⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] {L : ℝ}

/-- For an actual scale of the based tangent, the original closed presentation supplies
one countable atlas of its smooth locus. Its transitions, ordinary heat kernels and
distinguished compact masses use the same extracted closed rows and physical embeddings.
Each chart's tail works at every interior time and on every spatial subdomain. -/
theorem exists_native_atlas_and_compact_masses_on_pointed_tangent_stage
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩) (c : ℝ≥0) [NeZero c]
    (conc : G.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (closedTangentSourcePair G z c)) :
    ∃ (hI : ∀ o, (P.originalOpenPairs o).times.OrdConnected)
      (hIn : ∀ o, (P.originalOpenPairs o).times.Nontrivial)
      (compatible : RegularPartsCompatible P.originalOpenPairs) (σ : ℕ → ℕ) (_ : StrictMono σ)
      (ι : Type) (_ : Countable ι) (K : ι → ConvergenceChart
        (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (⋃ j, range (K j).lim.toSpaceTime) = smoothSet P.originalOpenComparison ∅ hI hIn compatible ∧
      (∀ j k, TransitionsTendstoId (K j) (K k)) ∧ (∀ j k, HeatKernelPairTendsto (K j) (K k)) ∧
      (∀ j, TimewiseTendsto (K j)) ∧ (∀ j, IsOpen (K j).lim.times) ∧
      ∀ j, ∃ o : ℕ, ∀ t (live : t ∈ interior (K j).lim.times)
        (U : Opens (K j).lim.Carrier) (x : U),
        let R := P.originalOpenPairs none
        let s : R.times := ⟨t, (K j).lim.times_subset (interior_subset live)⟩
        ∃ b : RegularSliceComparison ((K j).lim.metric t) x.val (fun i => P.metric i t)
          (P.sliceKernel t) (fun C => (R.conjugate.probability s : Measure (R.flow.Slice s)).real
            ((K j).lim.slice ⟨t, interior_subset live⟩ '' C)),
          b.domain = U ∧ b.seq = (fun i => σ (i + o)) ∧
          ∀ i, ∃ hi : t ∈ ((K j).chart (i + o)).times, ∀ y : b.domain,
            b.embed i y =
              (((K j).chart (i + o)).slice ⟨t, hi⟩ ((K j).toCarrier (i + o) y.val)).val := by
  obtain ⟨past, bounded⟩ := closedTangentSourcePair_strict_past_and_concentration G z c conc
  let setting := P.native_chart_setting_of_strict_past past bounded
  let hI := setting.ordConnected_times
  have hIn (o : Option ℕ) : (P.originalOpenPairs o).times.Nontrivial := by
    rw [P.actual_open_times_of_strict_past past]
    cases o with
    | none => exact (Iio_infinite (0 : ℝ)).nontrivial
    | some i =>
      apply (Ioo_infinite _).nontrivial
      have := Nat.cast_nonneg (α := ℝ) (P.depth i)
      linarith
  let hc := setting.regularPartsCompatible'
  obtain ⟨σ, mono, ι, count, K, cover, _, transitions, kernels, timewise, op⟩ :=
    thm921_atlas_of_setting_isOpen setting hI hIn hc id strictMono_id
  refine ⟨hI, hIn, hc, σ, mono, ι, count, K, ?_, transitions, kernels, timewise, op, ?_⟩
  · apply cover.trans
    apply inter_eq_left.mpr
    intro w _
    obtain ⟨s, above, neg⟩ := exists_between (show (w.time : ℝ) < 0 from w.time.2.1)
    exact ⟨s, neg, above⟩
  · intro j
    exact P.prescribed_compact_mass_comparison_of_strict_past past bounded σ mono (K j)

end RicciFlow.VolumeDichotomy
