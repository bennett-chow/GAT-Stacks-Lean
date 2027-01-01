/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRegularPointsOnSelectedAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartOverlap
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothFromActualEntropy

/-! # Actual smooth comparisons in every prescribed strict-past regular chart -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One extraction, chosen before the prescribed chart or pole, supplies all its local
metric and compact kernel-mass comparisons from the original closed sequence. -/
theorem original_regular_comparisons_of_chart_entropy
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let F := (P.originalOpenPairs none).flow
    let I := (P.originalOpenPairs none).times
    (∀ ε : ℝ, 0 < ε → ∀ (φ : F.RegularChart) (q : φ.Carrier) (t : φ.times),
      t.val ∈ φ.openTimes → φ.dim = 4 →
      let z := φ.toSpaceTime (q, t)
      ∃ s : I, ∃ hst : s < z.time,
        -ε / 2 ≤ (∫ y, -Real.log (F.regularPartHeatKernel z ⟨s, y⟩) -
          2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s)) ∂F.kernel s z.time hst.le z.point) - 2) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ (φ : (closedLimitStrictPast Q full).RegularChart) {t : ℝ}
        (ht : t ∈ φ.openTimes) (x : φ.Carrier),
        let τ : Q.times := ⟨t, full.ge (show t ≤ h from (φ.times_subset ht.1).le)⟩
        let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
        ∃ (c : RegularSliceComparison (φ.metric t) x (fun n => P.metric n t) (P.sliceKernel t)
          (fun B => μ.real (φ.slice ⟨t, ht.1⟩ '' B))) (o : ℕ), c.seq = fun i => σ (i+o) := by
  intro F I ages
  have conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := dim.symm ▸ hH
  obtain ⟨σ,hσ,ι,_,K,_,_,_,cover⟩ :=
    P.exists_original_atlas_covering_all_regular_chart_poles dim full pole hH h17 hthree ages
  refine ⟨σ,hσ,?_⟩
  let comparisonOnPair (R : MetricFlowPair (Iio h)) := ∀ (φ : R.flow.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (x : φ.Carrier),
    let τ : R.times := ⟨t, φ.times_subset ht.1⟩
    let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
    ∃ (c : RegularSliceComparison (φ.metric t) x (fun n => P.metric n t) (P.sliceKernel t)
      (fun B => μ.real (φ.slice ⟨t, ht.1⟩ '' B))) (o : ℕ), c.seq = fun i => σ (i+o)
  have base : comparisonOnPair (P.originalOpenPairs none) := by
    intro φ t ht x τ μ
    obtain ⟨j,y,hy,hit⟩ := cover φ ⟨t,ht.1⟩ ht x
    obtain ⟨o,compare⟩ := P.original_strict_past_comparisons_on_fixed_subsequence full conc σ hσ
      (fun _ : Unit => K j)
    obtain ⟨c,_,seq,_⟩ := compare id strictMono_id () t hy ⊤ ⟨y,by trivial⟩
    obtain ⟨c',same,_⟩ := c.exists_on_chart_overlap φ (K j).lim ht.1 (interior_subset hy)
      hit.symm μ (fun n => P.metric n t) (P.sliceKernel t)
    exact ⟨c',o,same.trans seq⟩
  have target : comparisonOnPair (closedOriginalStrictPastPair Q full) :=
    (P.originalOpenPairs_limit_eq_prescribed full) ▸ base
  exact target

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
