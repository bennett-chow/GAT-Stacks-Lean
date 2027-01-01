/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentAllComparisonsOnOneOriginalDiagonal
import RicciFlow.VolumeDichotomy.SelectedPhysicalSlicesOnBothTangentComparisons

/-! # A prescribed outer tangent with simultaneous control of metric jets and both volumes -/
noncomputable section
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

/-- Construct the actual tangent and choose one time with physical four-dimensional
slices on the same rows as the chart jets, volumes, entropy and transported
probabilities. In particular a later choice of compact tests leaves the tangent,
outer embedding and physical source times fixed. -/
theorem OriginalCalibratedTangentStages.exists_physical_tangent_with_prescribed_tests
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (conc : (closedLimitStrictPast Q full).IsHConcentrated
      (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0))
    (regular : ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ x : (closedLimitStrictPast Q full).Slice ⟨t, ht⟩,
      (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨t, ht⟩, x⟩ 4) :
    let G := closedLimitInteriorPast Q full hb
    let scale k := (2 : ℝ≥0)^C.exponent k
    let F k := closedTangentSourcePair G z (scale k)
    ∃ T : ClosedTangentSourceLimit (E := E) (N := N) F (-budget),
      let q n := scale (T.seq n)
      letI : ∀ n, NeZero (q n) := fun n => inferInstanceAs (NeZero ((2 : ℝ≥0)^C.exponent (T.seq n)))
      G.IsTangentFlowAlong ⟨0, le_rfl⟩ z T.limit q ∧
      ∃ S : SelectedInteriorTangentSlices Q full hb z T.limit q,
        S.time ∈ Ioo (-2 : ℝ) (-1) ∧
          ∃ (O : RetainedSliceProbabilityRows (varyingFamily (fun n => F (T.seq n)) T.limit)
            T.comparison S.time)
            (B : ∀ k, RetainedSliceProbabilityRows (C.stage k).poleRows
              (C.stage k).comparison S.time),
            S.subseq = O.row ∧ HEq S.correspondence (T.comparison.reindex (Option.map O.row)) ∧
              C.RealizesPrescribedTests T ⟨S.time, S.negative.le⟩ O B := by
  classical
  intro G scale F
  have diverges : Tendsto (fun k => (scale k : ℝ)) atTop atTop := by
    simpa only [scale, Function.comp_def, NNReal.coe_pow, NNReal.coe_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp C.growing.tendsto_atTop
  obtain ⟨T⟩ := exists_closedTangentSourceLimit F C.stage
  let q n := scale (T.seq n)
  letI : ∀ n, NeZero (scale n) := fun n => inferInstanceAs (NeZero ((2 : ℝ≥0)^C.exponent n))
  letI : ∀ n, NeZero (q n) := fun n => inferInstanceAs (NeZero (scale (T.seq n)))
  have tangent := isTangentFlowAlong_of_closedTangentSource_convergence G z T.limit T.pole q
    T.comparison T.converges
  obtain ⟨S, band, O, same, shared, stages⟩ :=
    T.exists_physical_slices_retaining_all_closed_stages scale C.stage diverges regular
  let B k := Classical.choice (stages k)
  exact ⟨T, tangent, S, band, O, B, same, shared,
    C.realizes_prescribed_tests_on_retained_rows T ⟨S.time, S.negative.le⟩ O B conc pos vanish⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
