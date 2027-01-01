/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFiniteSumExcessMass
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeExcessOfChartSum
import RicciFlow.VolumeDichotomy.ClosedOriginalWholeCarrierMetric
import RicciFlow.VolumeDichotomy.ClosedOriginalCoreCoverWeights
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactTestHeat

/-! # Joint heat and ordinary gradient-excess convergence of compact tests -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every compact smooth test on the prescribed earlier atlas lifts to a
single sequence of smooth functions on the original closed rows. It recovers
both its true ordinary gradient-excess integrals for every nonnegative slope
and its heat integrals for every convergent later pole on these same rows. -/
theorem original_compact_test_heat_and_excess (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K τ n
    let G := (SliceManifold.metric (R none).flow τ n).restrictOpen V
    let e (x : V) := SliceManifold.toSlice (F := (R none).flow) τ.2 x.val
    ∀ [SigmaCompactSpace V] (f : V → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      ∃ off : ℕ, ∀ θ : ℕ → ℕ, StrictMono θ →
        let row i := θ (i + off)
        ∃ ψ : ℕ → N → ℝ, (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i)) ∧
          (∀ l : ℝ, 0 ≤ l → Tendsto (fun i => ∫ z, max (Real.sqrt
            (normGradSqFun (P.metric (σ (row i)) τ) (ψ i) z) - l) 0
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric (σ (row i)) τ)) atTop
            (𝓝 (∫ z, max (Real.sqrt (normGradSqFun G f z) - l) 0
              ∂riemannianVolumeMeasure (𝓡 n) V G))) ∧
          ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
            C.PointConvergesWithin (fun o => (extend x xs o).time)
              (fun o => (extend x xs o).point) S → ∀ bt : τ.val < (x.time : ℝ),
              Tendsto (fun i => ∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (σ (row i)))
                (P.originalKernel (σ (row i))) (xs (row i)).time (xs (row i)).point.val τ) atTop
                (𝓝 (∫ z, e.extend f 0 z ∂(R none).flow.kernel τ x.time bt.le x.point)) := by
  classical
  intro R C n V G e _ f sf cf
  obtain ⟨B,hB,b,hb,g,sg,recover⟩ :=
    P.original_compact_seed_is_sum_of_prescribed_chart_seeds σ K τ n f sf cf
  let _ := hB
  let H k := tsupport (g k)
  let pb k := (sg k).1.some
  obtain ⟨A,hA,a,ha,w,sw,partition⟩ := P.original_chart_partition_on_finite_seed_cores
    σ K τ b hb pb H (fun k => (sg k).2.2)
  let _ := hA
  let pa j := (sw j).1.some
  obtain ⟨ma,amap⟩ := P.original_whole_metric_on_finite_charts σ (fun j => K (a j))
  obtain ⟨mb,bmap⟩ := P.original_whole_metric_on_finite_charts σ (fun k => K (b k))
  obtain ⟨oh,transport⟩ := P.original_heat_of_prescribed_finite_chart_sum
    full conc σ hσ (fun k => K (b k)) τ hb g sg
  let m := max ma mb
  refine ⟨m + oh,?_⟩
  intro θ hθ row
  have strict : StrictMono row := hθ.comp (strictMono_id.add_const _)
  have deep (i : ℕ) : m ≤ row i := le_trans (show m ≤ i + (m + oh) by omega) (hθ.id_le _)
  choose ua da ia ar ga using fun j => amap row strict (fun i => (le_max_left _ _).trans (deep i))
    j τ (interior_subset (ha j)) (pa j)
  choose ub db ib br gb using fun k => bmap row strict (fun i => (le_max_right _ _).trans (deep i))
    k τ (interior_subset (hb k)) (pb k)
  obtain ⟨u,sm,rep,heat⟩ := transport θ hθ
  let ψ (i : ℕ) (z : N) := ∑ k, u k (i + m) z
  have same k i : u k (i + m) = (ub k i).extend (g k) 0 := by
    obtain ⟨hi,rep'⟩ := rep k (i + m)
    obtain ⟨hj,map⟩ := br k i
    let coord (j : ℕ) (ht : τ.val ∈ ((K (b k)).chart j).times)
        (z : (K (b k)).lim.Carrier) : N :=
      (((K (b k)).chart j).slice ⟨τ,ht⟩ ((K (b k)).toCarrier j z)).val
    have identify {j j' : ℕ} (eq : j = j') (h : τ.val ∈ ((K (b k)).chart j).times)
        (h' : τ.val ∈ ((K (b k)).chart j').times) : coord j h = coord j' h' := by
      subst j'; rfl
    exact rep'.trans (congrArg (fun a : (K (b k)).lim.Carrier → N => a.extend (g k) 0)
      ((identify (congrArg θ (Nat.add_assoc i m oh)) hi hj).trans (funext map).symm))
  refine ⟨ψ,fun i => contMDiff_finsetSum fun k _ => sm k (i + m),?_,?_⟩
  · intro l hl
    have cv := P.original_excess_integral_of_prescribed_chart_sum full conc σ row hσ strict
      (fun j => K (a j)) (fun k => K (b k)) τ ha hb pa pb ua ub
      (fun j => .of_forall (ar j)) (fun k => .of_forall (br k)) da ia db ib ga
      w (fun j => (sw j).2.1) (fun j => (sw j).2.2) g
      (fun k => (sg k).2.1) (fun k => (sg k).2.2)
      l hl partition
    have target := P.original_partition_sum_eq_native_excess σ K τ a b ha hb pa pb w
      (fun j => (sw j).2.1) (fun j => (sw j).2.2) g (fun k => (sg k).2.2)
      l hl f sf recover partition
    have lim := cv.mono_right (congrArg (fun x : ℝ => 𝓝 x) target).le
    have source i : ψ i = fun z => ∑ k, (ub k i).extend (g k) 0 z :=
      funext fun z => Finset.sum_congr rfl fun k _ => congrFun (same k i) z
    apply lim.congr
    intro i
    rw [source]
  · intro x xs S conv bt
    have ht := (heat x xs S conv bt).comp (tendsto_add_atTop_nat m)
    have eq : (fun z => ∑ k, ((K (b k)).lim.slice ⟨τ,interior_subset (hb k)⟩).extend (g k) 0 z) =
        e.extend f 0 := funext recover
    let ν (j : ℕ) := conjugateKernelMeasure (P.metric (σ j)) (P.originalKernel (σ j))
      (xs j).time (xs j).point.val τ
    have lim := ht.mono_right (congrArg (fun obs : (R none).flow.Slice τ → ℝ =>
      𝓝 (∫ z, obs z ∂(R none).flow.kernel τ x.time bt.le x.point)) eq).le
    apply lim.congr
    intro i
    change (∫ z, ψ i z ∂ν (θ ((i + m) + oh))) = ∫ z, ψ i z ∂ν (row i)
    exact congrArg (fun j => ∫ z, ψ i z ∂ν (θ j)) (Nat.add_assoc i m oh)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
