/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRowsOnPrescribedComparisons
import RicciFlow.VolumeDichotomy.RegularSliceComparison

/-! # Compact kernel-mass tests in the closed presentation of a fixed outer tangent -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A compact test on a prescribed sequence of slice embeddings. After a finite
initial segment each original source row has an embedding in this comparison. -/
structure ClosedTangentChartCompactTest {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q) where
  chart : Q.flow.RegularChart
  time : ℝ
  live : time ∈ chart.times
  base : chart.Carrier
  comparison : RegularSliceComparison (chart.metric time) base
    (fun i => P.metric i time) (P.sliceKernel time)
    (fun C => (Q.conjugate.probability ⟨time, chart.times_subset live⟩ : Measure _).real
      (chart.slice ⟨time, live⟩ '' C))
  set : Set comparison.domain
  compact : IsCompact set
  offset : ℕ
  rows : ∀ i, comparison.seq i = i + offset

namespace ClosedTangentChartCompactTest
variable {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q}

/-- Use the specified embedding on each row at or beyond the finite offset. -/
def embed (B : ClosedTangentChartCompactTest P) (i : ℕ) : B.comparison.domain → N :=
  B.comparison.embed (i - B.offset)

/-- The distinguished mass of the compact set in its given stage chart. -/
def limitMass (B : ClosedTangentChartCompactTest P) : ℝ :=
  (Q.conjugate.probability ⟨B.time, B.chart.times_subset B.live⟩ : Measure _).real
    (B.chart.slice ⟨B.time, B.live⟩ '' (Subtype.val '' B.set))

/-- Every sufficiently late original row passes the compact test, including
sets of positive boundary mass. -/
theorem eventual_mass_test (B : ClosedTangentChartCompactTest P) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, B.offset ≤ i ∧ IsCompact (B.embed i '' B.set) ∧
      dist ((P.sliceKernel B.time i).real (B.embed i '' B.set)) B.limitMass < ε := by
  have mass := B.comparison.compactMass B.set B.compact
  obtain ⟨n, after⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp mass ε pos)
  apply eventually_atTop.mpr
  refine ⟨n + B.offset, fun i hi => ?_⟩
  have live : B.offset ≤ i := by omega
  have close := after (i - B.offset) (by omega)
  rw [B.rows, Nat.sub_add_cancel live] at close
  exact ⟨live,
    B.compact.image (B.comparison.localDiffeo (i - B.offset)).contMDiff.continuous, close⟩

end ClosedTangentChartCompactTest

/-- The original closed diagonal satisfies the compact tests on each of its first k
prescribed stage charts to tolerance εₖ. The point, kernel, metric family and index
belong to that same row. Compact sets may have positive boundary mass. This controls
the inner closed comparison for the specified outer tangent. -/
theorem ClosedTangentSourceLimit.exists_calibrated_diagonal_with_compact_kernel_masses
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (X : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (index : ℕ → ℕ → ℕ) (strict : ∀ k, StrictMono (index k))
    (ε anchor : ℕ → ℝ) (W : ℝ) (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0))
    (limit : Tendsto anchor atTop (𝓝 W))
    (similar : ∀ k, ∀ᶠ i in atTop, (P k).rowAlmostSelfsimilar i 0 ((P k).pole i) (ε k) 1)
    (nash : ∀ k, Tendsto (P k).unitNashAnchor atTop (𝓝 (anchor k)))
    (tests : ∀ k, ℕ → ClosedTangentChartCompactTest (P k)) :
    ∃ D : ClosedTangentSourceRows F P,
      let Y := X.withRows D
      Y.limit = X.limit ∧ Y.comparison = X.comparison ∧ Y.seq = X.seq ∧
      StrictMono (fun n => index (X.seq n) (D.inner (X.seq n))) ∧
      (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n) (ε (X.seq n)) 1) ∧
      Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
      ∀ n m, m ≤ X.seq n →
        let B := tests (X.seq n) m
        let j := D.inner (X.seq n)
        B.offset ≤ j ∧ IsCompact (B.embed j '' B.set) ∧
          dist ((Y.presentation.sliceKernel B.time n).real (B.embed j '' B.set))
            B.limitMass < ε (X.seq n) := by
  let test m k i :=
    let B := tests k m
    B.offset ≤ i ∧ IsCompact (B.embed i '' B.set) ∧
      dist (((P k).sliceKernel B.time i).real (B.embed i '' B.set)) B.limitMass < ε k
  obtain ⟨D,target,maps,seq,indices,good,entropy,mass⟩ :=
    X.exists_calibrated_rows_with_prescribed_tests P index strict ε anchor W pos vanish
      limit similar nash test (fun k m _ =>
        (tests k m).eventual_mass_test (pos k))
  exact ⟨D,target,maps,seq,indices,good,entropy,fun n m hm => mass n m hm⟩

end RicciFlow.VolumeDichotomy
