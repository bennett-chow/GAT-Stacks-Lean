/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCalibratedTangentStages
import RicciFlow.VolumeDichotomy.ClosedPointedTangentStageNativeAtlas
import RicciFlow.VolumeDichotomy.ClosedTangentMetricAndBothVolumesOnNativeCharts
import RicciFlow.VolumeDichotomy.ClosedTangentActualMeasuresInOneRetainedSpace

/-! # A prescribed outer tangent with simultaneous control of metric jets and both volumes -/
noncomputable section
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h b L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q}
  {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {budget W : ℝ} {ε : ℕ → ℝ} {poles : ℕ → N}

/-- Metric jets, unweighted and weighted compact volumes, and ambient transport
on identical original closed-flow rows, with their physical clocks and poles. -/
def OriginalCalibratedTangentStages.RealizesPrescribedTests
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (T : ClosedTangentSourceLimit (E := E) (N := N)
      (fun k => closedTangentSourcePair (closedLimitInteriorPast Q full hb) z
        ((2 : ℝ≥0) ^ C.exponent k)) (-budget))
    (t : Iic (0 : ℝ))
    (O : RetainedSliceProbabilityRows (varyingFamily (fun n => closedTangentSourcePair
      (closedLimitInteriorPast Q full hb) z ((2 : ℝ≥0) ^ C.exponent (T.seq n))) T.limit)
        T.comparison t)
    (B : ∀ k, RetainedSliceProbabilityRows (C.stage k).poleRows (C.stage k).comparison t) : Prop :=
  let G := closedLimitInteriorPast Q full hb
  let scale k := (2 : ℝ≥0) ^ C.exponent k
  let F k := closedTangentSourcePair G z (scale k)
  ∀ (σ : ℕ → ℕ → ℕ) (mono : ∀ k, StrictMono (σ k)),
    let row k := (B k).row ∘ σ k
    let R k := (C.stage k).subsequence (row k) ((B k).strict.comp (mono k)).tendsto_atTop
    ∀ tests : ∀ k, ℕ → NativeClosedStageCompactSet (C.stage k) (row k),
      ∃ D : ClosedTangentSourceRows F R,
        let Y := T.withRows D
        let index n := C.row (T.seq n) (row (T.seq n) (D.inner (T.seq n)))
        Y.limit = T.limit ∧ Y.comparison = T.comparison ∧ Y.seq = T.seq ∧
        StrictMono index ∧
        (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n)
          (ε (T.seq n)) 1) ∧ Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
        (∀ n m, m ≤ T.seq n → ∀ j ≤ T.seq n,
          (tests (T.seq n) m).TestsMetricVolumeAndHeat j (D.inner (T.seq n))
            (ε (T.seq n))) ∧
        T.HasGluedOriginalSliceMeasures C.stage t O B (fun k => σ k (D.inner k)) ∧
        ∀ n, MapsTo (fun s : ℝ => b + s / (scale (T.seq n) : ℝ)^2)
            (closedPoleSlab (Y.presentation.depth n) 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (index n)) h hh).carrier ∧
          Y.presentation.metric n = rescaledMetricFamily (P.metric (index n))
            ((scale (T.seq n) : ℝ)^2) (sq_scale_pos (c := scale (T.seq n))) b ∧
          Y.presentation.pole n = poles (index n)

/-- The selected time and both levels of comparison may already have been fixed
by the physical source regularity theorem. Choose the testing diagonal afterward. -/
theorem OriginalCalibratedTangentStages.realizes_prescribed_tests_on_retained_rows
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (T : ClosedTangentSourceLimit (E := E) (N := N)
      (fun k => closedTangentSourcePair (closedLimitInteriorPast Q full hb) z
        ((2 : ℝ≥0) ^ C.exponent k)) (-budget))
    (t : Iic (0 : ℝ))
    (O : RetainedSliceProbabilityRows (varyingFamily (fun n => closedTangentSourcePair
      (closedLimitInteriorPast Q full hb) z ((2 : ℝ≥0) ^ C.exponent (T.seq n))) T.limit)
        T.comparison t)
    (B : ∀ k, RetainedSliceProbabilityRows (C.stage k).poleRows (C.stage k).comparison t)
    (conc : (closedLimitStrictPast Q full).IsHConcentrated
      (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0)) : C.RealizesPrescribedTests T t O B := by
  classical
  unfold RealizesPrescribedTests
  intro G scale F σ mono row R tests
  have source := interiorPastFlow_concentrated (closedLimitStrictPast Q full) conc hb
  have stages k := closedTangentSourcePair_strict_past_and_concentration G z (scale k) source
  let test m k i := ∀ j ≤ k, (tests k m).TestsMetricVolumeAndHeat j i (ε k)
  have late k m : ∀ᶠ i in atTop, test m k i := by
    have finite := (eventually_all_finset (Finset.range (k + 1))).mpr fun j _ =>
      (tests k m).eventually_tests_metric_volume_and_heat ((B k).strict.comp (mono k))
        (stages k).1 (stages k).2 j (pos k)
    exact finite.mono fun i hi j hj => hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨D, target, maps, seq, strict, good, entropy, tested, costs⟩ :=
    T.exists_calibrated_rows_with_vanishing_inner_cost C.stage C.row C.strict B σ mono
      ε C.anchor W pos vanish C.zeroAge C.similar C.atScale test (fun k m _ => late k m)
  refine ⟨D, target, maps, seq, strict, good, entropy, tested,
    T.original_probabilities_converge_in_one_retained_space C.stage t O B _ costs, ?_⟩
  intro n
  let Y := T.withRows D
  have src := C.physical (T.seq n) (row (T.seq n) (D.inner (T.seq n)))
  exact ⟨(Y.depth_eq n).symm ▸ src.1, (Y.metric_eq n).trans src.2.1,
    (Y.pole_eq n).trans src.2.2⟩

/-- Choose one retained time in the prescribed outer tangent and all the original
closed stages. A further chart extraction at each stage and any prescribed family
of chart compacts are allowed. One closed-flow diagonal realizes all metric jets,
both compact measures, the original entropy calibration and convergence in W₁ to
the actual outer tangent probability. -/
theorem OriginalCalibratedTangentStages.exists_diagonal_with_all_prescribed_comparisons
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (conc : (closedLimitStrictPast Q full).IsHConcentrated
      (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0))
    (bad : ℕ → Set ℝ) (null : ∀ k, volume (bad k) = 0) :
    let G := closedLimitInteriorPast Q full hb
    let scale k := (2 : ℝ≥0) ^ C.exponent k
    let F k := closedTangentSourcePair G z (scale k)
    ∃ T : ClosedTangentSourceLimit (E := E) (N := N) F (-budget),
      ∃ (t : Iic (0 : ℝ)) (_ : (t : ℝ) ∈ Ioo (-2 : ℝ) (-1)),
        (∀ k, (t : ℝ) ∉ bad k) ∧
        ∃ (O : RetainedSliceProbabilityRows (varyingFamily (fun n => F (T.seq n)) T.limit)
          T.comparison t)
          (B : ∀ k, RetainedSliceProbabilityRows (C.stage k).poleRows (C.stage k).comparison t),
          C.RealizesPrescribedTests T t O B := by
  classical
  intro G scale F
  obtain ⟨T⟩ := exists_closedTangentSourceLimit F C.stage
  obtain ⟨s, band, avoids, ⟨O⟩, allStages⟩ :=
    T.exists_common_retained_time_for_all_presentations C.stage bad null
  let t : Iic (0 : ℝ) := ⟨s, band.2.le.trans (by norm_num)⟩
  let B k := Classical.choice (allStages k)
  exact ⟨T, t, band, avoids, O, B,
    C.realizes_prescribed_tests_on_retained_rows T t O B conc pos vanish⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
