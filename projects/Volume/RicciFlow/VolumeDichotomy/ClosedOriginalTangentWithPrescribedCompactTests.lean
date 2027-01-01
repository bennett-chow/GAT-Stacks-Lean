/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCalibratedTangentStages
import RicciFlow.VolumeDichotomy.ClosedPointedTangentStageNativeAtlas
import RicciFlow.VolumeDichotomy.ClosedTangentCompactTestsFromNativeConvergenceCharts

/-! # One original closed presentation realizing the prescribed compact kernel tests -/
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

/-- Fix the tangent before choosing the source-stage charts. For any extraction
of each stage and countably many prescribed compact tests there, one increasing
sequence of the actual original closed flow satisfies the tests and retains the
entropy anchor. Its metric, terminal pole and physical clock are identified. -/
theorem OriginalCalibratedTangentStages.exists_tangent_with_original_compact_tests
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (conc : (closedLimitStrictPast Q full).IsHConcentrated
      (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0)) :
    let G := closedLimitInteriorPast Q full hb
    let scale k := (2 : ℝ≥0)^C.exponent k
    let F k := closedTangentSourcePair G z (scale k)
    ∃ X : ClosedTangentSourceLimit (E := E) (N := N) F (-budget),
      ∀ (σ : ℕ → ℕ → ℕ) (mono : ∀ k, StrictMono (σ k))
        (tests : ∀ k, ℕ → NativeClosedStageCompactSet (C.stage k) (σ k)),
        let R k := (C.stage k).subsequence (σ k) (mono k).tendsto_atTop
        ∃ D : ClosedTangentSourceRows F R,
          let Y := X.withRows D
          let index n := C.row (X.seq n) (σ (X.seq n) (D.inner (X.seq n)))
          Y.limit = X.limit ∧ Y.comparison = X.comparison ∧ Y.seq = X.seq ∧ StrictMono index ∧
          (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n) (ε (X.seq n)) 1) ∧
          Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
          (∀ n m, m ≤ X.seq n →
            let B := tests (X.seq n) m
            let j := D.inner (X.seq n)
            B.time ∈ (B.chart.chart j).times ∧ IsCompact (B.rowMap j '' B.set) ∧
            dist ((Y.presentation.sliceKernel B.time n).real (B.rowMap j '' B.set))
              B.mass < ε (X.seq n)) ∧
          ∀ n, MapsTo (fun t : ℝ => b + t / (scale (X.seq n) : ℝ)^2)
              (closedPoleSlab (Y.presentation.depth n) 0 (le_refl 0)).carrier
              (closedPoleSlab (P.depth (index n)) h hh).carrier ∧
            Y.presentation.metric n = rescaledMetricFamily (P.metric (index n))
              ((scale (X.seq n) : ℝ)^2) (sq_scale_pos (c := scale (X.seq n))) b ∧
            Y.presentation.pole n = poles (index n) := by
  intro G scale F
  obtain ⟨X⟩ := exists_closedTangentSourceLimit F C.stage
  refine ⟨X, ?_⟩
  intro σ mono tests R
  have sourceConc := interiorPastFlow_concentrated (closedLimitStrictPast Q full) conc hb
  have stages k := closedTangentSourcePair_strict_past_and_concentration G z (scale k) sourceConc
  obtain ⟨D, target, maps, seq, strict, good, entropy, mass⟩ :=
    X.exists_diagonal_testing_native_chart_compacts C.stage C.row C.strict ε C.anchor W pos
      vanish C.zeroAge C.similar C.atScale (fun k => (stages k).1) (fun k => (stages k).2)
      σ mono tests
  refine ⟨D, target, maps, seq, strict, good, entropy, mass, ?_⟩
  intro n
  let Y := X.withRows D
  have src := C.physical (X.seq n) (σ (X.seq n) (D.inner (X.seq n)))
  exact ⟨(Y.depth_eq n).symm ▸ src.1, (Y.metric_eq n).trans src.2.1,
    (Y.pole_eq n).trans src.2.2⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
