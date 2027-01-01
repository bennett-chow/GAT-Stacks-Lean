/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCalibratedTangentStages
import RicciFlow.VolumeDichotomy.ClosedPointedTangentStageNativeAtlas
import RicciFlow.VolumeDichotomy.ClosedTangentMetricAndBothVolumesOnNativeCharts

/-! # A prescribed outer tangent with simultaneous control of metric jets and both volumes -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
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

/-- After fixing the outer tangent and its correspondence, choose any chart extractions
and countably many chart compacts. Along one increasing diagonal of the original closed flow,
the metric jets through order k and both compact measures agree up to the stage-k tolerance.
The original clock, pole and metric and the zero-age Nash anchor are retained. -/
theorem OriginalCalibratedTangentStages.realize_metric_volume_and_heat_on_original_rows
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (conc : (closedLimitStrictPast Q full).IsHConcentrated
      (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0)) :
    let G := closedLimitInteriorPast Q full hb
    let scale k := (2 : ℝ≥0)^C.exponent k
    let F k := closedTangentSourcePair G z (scale k)
    ∀ (X : ClosedTangentSourceLimit (E := E) (N := N) F (-budget))
      (σ : ℕ → ℕ → ℕ) (mono : ∀ k, StrictMono (σ k))
      (tests : ∀ k, ℕ → NativeClosedStageCompactSet (C.stage k) (σ k)),
      let R k := (C.stage k).subsequence (σ k) (mono k).tendsto_atTop
      ∃ D : ClosedTangentSourceRows F R,
        let Y := X.withRows D
        let index n := C.row (X.seq n) (σ (X.seq n) (D.inner (X.seq n)))
        Y.limit = X.limit ∧ Y.comparison = X.comparison ∧ Y.seq = X.seq ∧ StrictMono index ∧
        (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n) (ε (X.seq n)) 1) ∧
        Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
        (∀ n m, m ≤ X.seq n → ∀ j ≤ X.seq n,
          (tests (X.seq n) m).TestsMetricVolumeAndHeat j (D.inner (X.seq n)) (ε (X.seq n))) ∧
        ∀ n, MapsTo (fun t : ℝ => b + t / (scale (X.seq n) : ℝ)^2)
            (closedPoleSlab (Y.presentation.depth n) 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (index n)) h hh).carrier ∧
          Y.presentation.metric n = rescaledMetricFamily (P.metric (index n))
            ((scale (X.seq n) : ℝ)^2) (sq_scale_pos (c := scale (X.seq n))) b ∧
          Y.presentation.pole n = poles (index n) := by
  intro G scale F X σ mono tests R
  have source := interiorPastFlow_concentrated (closedLimitStrictPast Q full) conc hb
  have stages k := closedTangentSourcePair_strict_past_and_concentration G z (scale k) source
  let test (m k i : ℕ) := ∀ j ≤ k, (tests k m).TestsMetricVolumeAndHeat j i (ε k)
  have late (k m : ℕ) : ∀ᶠ i in atTop, test m k i := by
    have finite := (eventually_all_finset (Finset.range (k + 1))).mpr fun j _ =>
      (tests k m).eventually_tests_metric_volume_and_heat (mono k) (stages k).1
        (stages k).2 j (pos k)
    exact finite.mono fun i hi j hj => hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨D, target, maps, seq, strict, good, entropy, tested⟩ :=
    X.exists_calibrated_rows_with_prescribed_tests R (fun k => C.row k ∘ σ k)
      (fun k => (C.strict k).comp (mono k)) ε C.anchor W pos vanish C.zeroAge
      (fun k => (mono k).tendsto_atTop.eventually (C.similar k))
      (fun k => (C.atScale k).comp (mono k).tendsto_atTop) test (fun k m _ => late k m)
  refine ⟨D, target, maps, seq, strict, good, entropy, tested, ?_⟩
  intro n
  let Y := X.withRows D
  have src := C.physical (X.seq n) (σ (X.seq n) (D.inner (X.seq n)))
  exact ⟨(Y.depth_eq n).symm ▸ src.1, (Y.metric_eq n).trans src.2.1,
    (Y.pole_eq n).trans src.2.2⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
