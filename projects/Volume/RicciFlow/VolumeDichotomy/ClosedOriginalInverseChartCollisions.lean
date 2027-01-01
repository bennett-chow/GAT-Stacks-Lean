/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSliceTransitions
import RicciFlow.VolumeDichotomy.ClosedRegularSliceGluedInjectivity

/-! # Eventual injectivity of a glued inverse on the prescribed regular chart images -/

noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A moving physical point in the second chart whose limit also lies in the
first chart acquires first-chart coordinates converging to that precise point.
The actual source point is preserved at every sufficiently late index. -/
theorem original_strict_past_lift_moving_overlap
    (σ : ℕ → ℕ) (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times) (p : A.lim.Carrier) (q : B.lim.Carrier)
    (eq : A.lim.toSpaceTime (p, ⟨t, ha⟩) = B.lim.toSpaceTime (q, ⟨t, hb⟩))
    (k : ℕ → ℕ) (hk : StrictMono k) (admit : ∀ i, t ∈ (B.chart (k i)).times)
    (z : ℕ → B.lim.Carrier) (hz : Tendsto z atTop (𝓝 q)) :
    ∃ w : ℕ → A.lim.Carrier, Tendsto w atTop (𝓝 p) ∧ ∀ᶠ i in atTop,
      ∃ hit : t ∈ (A.chart (k i)).times,
        (((A.chart (k i)).slice ⟨t, hit⟩ (A.toCarrier (k i) (w i))).val : N) =
          ((B.chart (k i)).slice ⟨t, admit i⟩ (B.toCarrier (k i) (z i))).val := by
  let xs i := (B.chart (k i)).toSpaceTime (B.toCarrier (k i) (z i), ⟨t, admit i⟩)
  have conv := (B.converges_iff k hk q ⟨t, hb⟩ xs).mpr
    ⟨fun i => (z i, t), .of_forall fun i => ⟨admit i, hb, rfl⟩, hz.prodMk_nhds tendsto_const_nhds⟩
  rw [← eq] at conv
  obtain ⟨w, actual, hw⟩ := (A.converges_iff k hk p ⟨t, ha⟩ xs).mp conv
  refine ⟨fun i => (w i).1, hw.fst_nhds, ?_⟩
  filter_upwards [actual] with i hi
  obtain ⟨ht, _, row⟩ := hi
  have same : (w i).2 = t := by
    simpa only [xs, RegularChart.toSpaceTime_time] using congrArg (fun y => (y.time : ℝ)) row
  let hit : t ∈ (A.chart (k i)).times := same ▸ ht
  have eqTime : (⟨(w i).2, ht⟩ : (A.chart (k i)).times) = ⟨t, hit⟩ := Subtype.ext same
  have row' := (congrArg (fun τ : (A.chart (k i)).times =>
    (A.chart (k i)).toSpaceTime (A.toCarrier (k i) (w i).1, τ)) eqTime).symm.trans row
  exact ⟨hit, congrArg (fun y : (P.originalOpenPairs (some (σ (k i)))).flow.SpaceTime =>
    (show N from y.point.val)) row'⟩

/-- A glued inverse is eventually one-to-one on two physical compact chart
images once it converges in each chart and is locally injective there. -/
theorem original_injectivity_between_prescribed_cores
    (σ : ℕ → ℕ) (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times) (o : ℕ)
    (hta : ∀ i, t ∈ (A.chart (i + o)).times) (htb : ∀ i, t ∈ (B.chart (i + o)).times)
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] (g : ℕ → N → Z)
    (f : A.lim.Carrier → Z) (h : B.lim.Carrier → Z) (U : Set A.lim.Carrier) (V : Set B.lim.Carrier)
    (hU : IsCompact U) (hV : IsCompact V) :
    let a (i : ℕ) (p : A.lim.Carrier) : N :=
      ((A.chart (i + o)).slice ⟨t, hta i⟩ (A.toCarrier (i + o) p)).val
    let b (i : ℕ) (p : B.lim.Carrier) : N :=
      ((B.chart (i + o)).slice ⟨t, htb i⟩ (B.toCarrier (i + o) p)).val
    (∀ x ∈ U, Tendsto (fun q : ℕ × A.lim.Carrier => g q.1 (a q.1 q.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (f x))) →
    (∀ y ∈ V, Tendsto (fun q : ℕ × B.lim.Carrier => g q.1 (b q.1 q.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (h y))) →
    (∀ x ∈ U, ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, InjOn (g i ∘ a i) W) →
    (∀ x ∈ U, ∀ y ∈ V, f x = h y →
      A.lim.toSpaceTime (x, ⟨t, ha⟩) = B.lim.toSpaceTime (y, ⟨t, hb⟩)) →
    ∀ᶠ i in atTop, ∀ x ∈ U, ∀ y ∈ V, g i (a i x) = g i (b i y) → a i x = b i y := by
  intro a b ca cb inj identify
  let : SecondCountableTopology A.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin A.lim.dim)) _
  let : SecondCountableTopology B.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin B.lim.dim)) _
  apply closedRegularSlice_eventual_separation_of_compact_cores a b g f h hU hV ca cb inj
  intro x hx y hy same k hk z hz
  obtain ⟨w, conv, rows⟩ := P.original_strict_past_lift_moving_overlap σ A B t ha hb x y
    (identify x hx y hy same) (fun i => k i+o) (hk.add_const o) (fun i => htb (k i)) z hz
  exact ⟨w, conv, rows.mono fun i hi => hi.choose_spec⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
