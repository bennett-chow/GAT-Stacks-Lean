/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeChartCompactMassOnAnOpenAncientLimit
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRowsOnPrescribedComparisons

/-! # Calibrated tangent diagonals testing compact sets in prescribed convergence charts -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Only the original convergence chart, a physical interior time and a compact set
are specified. The native measure convergence is derived from these data. -/
structure NativeClosedStageCompactSet
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
    (σ : ℕ → ℕ) where
  chart : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
    (P.originalOpenComparison.reindex (Option.map σ)) ∅
  time : ℝ
  live : time ∈ interior chart.lim.times
  set : Set chart.lim.Carrier
  compact : IsCompact set

namespace NativeClosedStageCompactSet
variable {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q} {σ : ℕ → ℕ}

open Classical in
/-- The actual row embedding at the tested time. The fallback is used only outside
the chart's time domain, which the diagonal excludes. -/
def rowMap (B : NativeClosedStageCompactSet P σ) (i : ℕ) (y : B.chart.lim.Carrier) : N :=
  if ht : B.time ∈ (B.chart.chart i).times then
    ((B.chart.chart i).slice ⟨B.time, ht⟩ (B.chart.toCarrier i y)).val else P.pole (σ i)

/-- On an active row the tested map is exactly the physical chart map. -/
theorem rowMap_of_live (B : NativeClosedStageCompactSet P σ) (i : ℕ)
    (ht : B.time ∈ (B.chart.chart i).times) (y : B.chart.lim.Carrier) :
    B.rowMap i y = ((B.chart.chart i).slice ⟨B.time, ht⟩ (B.chart.toCarrier i y)).val := by
  unfold rowMap
  exact dite_eq_left ht

/-- Distinguished slice mass of the given compact set in the stage's original pair. -/
def mass (B : NativeClosedStageCompactSet P σ) : ℝ :=
  let R := P.originalOpenPairs none
  let τ : R.times := ⟨B.time, B.chart.lim.times_subset (interior_subset B.live)⟩
  (R.conjugate.probability τ : Measure (R.flow.Slice τ)).real
    (B.chart.lim.slice ⟨B.time, interior_subset B.live⟩ '' B.set)

/-- On the original sequence of closed rows, the chart maps at a fixed interior time
carry the chosen compact with its actual limiting mass. No boundary condition is needed. -/
theorem eventually_compact_mass (B : NativeClosedStageCompactSet P σ) (mono : StrictMono σ)
    (past : Iio (0 : ℝ) ⊆ Q.times)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, B.time ∈ (B.chart.chart i).times ∧ IsCompact (B.rowMap i '' B.set) ∧
      dist ((P.sliceKernel B.time (σ i)).real (B.rowMap i '' B.set)) B.mass < ε := by
  classical
  have active := B.chart.eventually_embedding.mono fun i hi => hi.1 (interior_subset B.live)
  rcases B.set.eq_empty_or_nonempty with empty | ⟨x, hx⟩
  · filter_upwards [active] with i hi
    simpa only [empty, image_empty, isCompact_empty, mass, measureReal_empty, dist_self,
      true_and] using And.intro hi pos
  obtain ⟨o, choices⟩ := P.prescribed_compact_mass_comparison_of_strict_past past conc
    σ mono B.chart
  obtain ⟨c, domain, rows, maps⟩ := choices B.time B.live ⊤ ⟨x, mem_univ x⟩
  let incl (y : B.chart.lim.Carrier) : c.domain := ⟨y, by rw [domain]; exact mem_univ y⟩
  have compact := B.compact.image (show Continuous incl from continuous_id.subtype_mk _)
  have projected : Subtype.val '' (incl '' B.set) = B.set := by
    rw [image_image]
    exact image_id _
  have limit := c.compactMass (incl '' B.set) compact
  rw [projected] at limit
  obtain ⟨n, enough⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp limit ε pos)
  apply eventually_atTop.mpr
  refine ⟨n + o, fun i hi => ?_⟩
  have clock : i - o + o = i := Nat.sub_add_cancel (by omega)
  have eqrow : c.seq (i - o) = σ i := (congrFun rows (i - o)).trans (congrArg σ clock)
  obtain ⟨live, embed⟩ := maps (i - o)
  have activeRow : B.time ∈ (B.chart.chart i).times := clock ▸ live
  have images : c.embed (i - o) '' (incl '' B.set) = B.rowMap i '' B.set := by
    rw [image_image]
    apply image_congr
    intro y _
    exact ((embed (incl y)).trans (B.rowMap_of_live (i - o + o) live y).symm).trans
      (congrArg (fun k => B.rowMap k y) clock)
  have close := enough (i - o) (by omega)
  have isCompact := compact.image (c.localDiffeo (i - o)).contMDiff.continuous
  rw [eqrow, images] at close
  exact ⟨activeRow, images ▸ isCompact, close⟩

end NativeClosedStageCompactSet

/-- The same original closed rows retain the first k compact chart tests, pointed
almost selfsimilarity, the limiting Nash anchor and the specified outer tangent. -/
theorem ClosedTangentSourceLimit.exists_diagonal_testing_native_chart_compacts
    {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (X : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (index : ℕ → ℕ → ℕ) (strict : ∀ k, StrictMono (index k))
    (ε anchor : ℕ → ℝ) (W : ℝ) (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0))
    (limit : Tendsto anchor atTop (𝓝 W))
    (similar : ∀ k, ∀ᶠ i in atTop, (P k).rowAlmostSelfsimilar i 0 ((P k).pole i) (ε k) 1)
    (nash : ∀ k, Tendsto (P k).unitNashAnchor atTop (𝓝 (anchor k)))
    (past : ∀ k, Iio (0 : ℝ) ⊆ (F k).times)
    (conc : ∀ k, (F k).flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ → ℕ) (mono : ∀ k, StrictMono (σ k))
    (tests : ∀ k, ℕ → NativeClosedStageCompactSet (P k) (σ k)) :
    let R k := (P k).subsequence (σ k) (mono k).tendsto_atTop
    ∃ D : ClosedTangentSourceRows F R,
      let Y := X.withRows D
      Y.limit = X.limit ∧ Y.comparison = X.comparison ∧ Y.seq = X.seq ∧
      StrictMono (fun n => index (X.seq n) (σ (X.seq n) (D.inner (X.seq n)))) ∧
      (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n) (ε (X.seq n)) 1) ∧
      Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
      ∀ n m, m ≤ X.seq n →
        let B := tests (X.seq n) m
        let j := D.inner (X.seq n)
        B.time ∈ (B.chart.chart j).times ∧ IsCompact (B.rowMap j '' B.set) ∧
          dist ((Y.presentation.sliceKernel B.time n).real (B.rowMap j '' B.set))
            B.mass < ε (X.seq n) := by
  intro R
  let test m k i :=
    let B := tests k m
    B.time ∈ (B.chart.chart i).times ∧ IsCompact (B.rowMap i '' B.set) ∧
      dist (((P k).sliceKernel B.time (σ k i)).real (B.rowMap i '' B.set)) B.mass < ε k
  obtain ⟨D, target, maps, seq, indices, good, entropy, mass⟩ :=
    X.exists_calibrated_rows_with_prescribed_tests R (fun k => index k ∘ σ k)
      (fun k => (strict k).comp (mono k)) ε anchor W pos vanish limit
      (fun k => (mono k).tendsto_atTop.eventually (similar k))
      (fun k => (nash k).comp (mono k).tendsto_atTop) test
      (fun k m _ => (tests k m).eventually_compact_mass (mono k) (past k) (conc k) (pos k))
  exact ⟨D, target, maps, seq, indices, good, entropy, fun n m hm => mass n m hm⟩

end RicciFlow.VolumeDichotomy
