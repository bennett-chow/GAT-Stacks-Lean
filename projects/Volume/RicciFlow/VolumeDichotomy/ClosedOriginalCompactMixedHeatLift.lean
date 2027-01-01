/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingPoleDirectionalSum
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingPoleMixedSum
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeDirectionalOfChartSum
import RicciFlow.VolumeDichotomy.ClosedFiniteChartMixedRecovery
import RicciFlow.VolumeDichotomy.ClosedFiniteGeometricSeedBounds
import RicciFlow.VolumeDichotomy.ClosedOriginalWholeCarrierMetric
import RicciFlow.VolumeDichotomy.ClosedOriginalCoreCoverWeights
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactTestHeat
import RicciFlow.VolumeDichotomy.ClosedLineMixedCompactHeatSeed

/-! # Lifting a native compact test with its mixed heat and absolute directional derivative -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A single physical lift of an arbitrary compact smooth test recovers its mixed heat
against every uniformly continuous height observable and its absolute directional
energy against each converging later pole. Overlapping summands are differentiated together. -/
theorem original_compact_test_mixed_heat_and_directional (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (s : (P.originalOpenPairs none).times) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let maps := P.originalOpenComparison.reindex (Option.map σ)
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K s n
    let G := (SliceManifold.metric (R none).flow s n).restrictOpen V
    let e (x : V) := SliceManifold.toSlice (F := (R none).flow) s.2 x.val
    ∀ [SigmaCompactSpace V] (u : (R none).flow.Slice s → ℝ) (Y : ℕ → N → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (u ∘ e) →
      (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (Y i)) →
      (∀ (j : ι) (hj : s.val ∈ interior (K j).lim.times) (_q : (K j).lim.Carrier)
        (r : ℕ → ℕ), StrictMono r → ∀ a : ℕ → (K j).lim.Carrier → N,
        (∀ᶠ i in atTop, ∃ hi : s.val ∈ ((K j).chart (r i)).times, ∀ x,
          a i x = (((K j).chart (r i)).slice ⟨s,hi⟩ ((K j).toCarrier (r i) x)).val) →
        let b := u ∘ (K j).lim.slice ⟨s,interior_subset hj⟩
        ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ b ∧ ∀ x,
          MapCInfConvergenceOnCompacts (extChartAt (𝓡 (K j).lim.dim) x).target
            (fun i => scalarOnE (I := 𝓡 (K j).lim.dim) x (Y (r i) ∘ a i))
            (scalarOnE (I := 𝓡 (K j).lim.dim) x b)) →
      ∀ f : V → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      ∃ (off : ℕ) (ψ : ℕ → N → ℝ) (B C : ℝ),
        let r i := i + off
        let m i := P.metric (σ (r i)) s
        (∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (ψ i) ∧ ∀ x, |ψ i x| ≤ B) ∧
        (∀ᶠ i in atTop, ∀ μ : Measure N, IsProbabilityMeasure μ →
          (∫ z, normGradSqFun (m i) (ψ i) z ∂μ) ≤ C) ∧
        ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
          maps.PointConvergesWithin (fun o => (extend x xs o).time)
            (fun o => (extend x xs o).point) S → ∀ hst : s.val < (x.time : ℝ),
          let μ := (R none).flow.kernel s x.time hst.le x.point
          let ν i := conjugateKernelMeasure (P.metric (σ (r i))) (P.originalKernel (σ (r i)))
            (xs (r i)).time (xs (r i)).point.val s
          (∀ χ : ℝ → ℝ, UniformContinuous χ →
            Tendsto (fun i => ∫ z, ψ i z * χ (Y (r i) z) ∂ν i) atTop
              (𝓝 (∫ z, e.extend (fun q => f q * χ (u (e q))) 0 z ∂μ))) ∧
            Tendsto (fun i => ∫ z, |(m i).inner z (gradientFun (m i) (Y (r i)) z)
              (gradientFun (m i) (ψ i) z)| ∂ν i) atTop
              (𝓝 (∫ z, e.extend (fun q => |G.inner q (gradientFun G (u ∘ e) q)
                (gradientFun G f q)|) 0 z ∂μ)) := by
  classical
  intro R maps n V G e _ u Y su sY jets f sf cf
  obtain ⟨B,hB,b,hb,g,sg,recover⟩ :=
    P.original_compact_seed_is_sum_of_prescribed_chart_seeds σ K s n f sf cf
  let _ := hB
  let pb k := (sg k).1.some
  obtain ⟨A,hA,a,ha,w,sw,part⟩ := P.original_chart_partition_on_finite_seed_cores σ K s b hb pb
    (fun k => tsupport (g k)) (fun k => (sg k).2.2)
  let _ := hA
  let pa j := (sw j).1.some
  obtain ⟨ma,amap⟩ := P.original_whole_metric_on_finite_charts σ (fun j => K (a j))
  obtain ⟨mb,bmap⟩ := P.original_whole_metric_on_finite_charts σ (fun k => K (b k))
  obtain ⟨od,dir⟩ := P.original_moving_pole_absolute_directional_chart_sum full conc σ hσ
    (fun j => K (a j)) (fun k => K (b k))
  obtain ⟨om,mix⟩ := P.original_moving_pole_mixed_chart_sum full conc σ hσ (fun k => K (b k))
  let off := ma + mb + od + om
  let r (i : ℕ) := i + off
  have strict : StrictMono r := fun _ _ lt => Nat.add_lt_add_right lt _
  choose ua da ia ar ga using fun j => amap r strict (fun i => by dsimp [r,off]; omega)
    j s (interior_subset (ha j)) (pa j)
  choose ub db ib br gb using fun k => bmap r strict (fun i => by dsimp [r,off]; omega)
    k s (interior_subset (hb k)) (pb k)
  let ψ i (z : N) := ∑ k, (ub k i).extend (g k) 0 z
  obtain ⟨cap,en,sm,bound⟩ := closedLine_finite_chart_seed_sum_initial_bounds
    (fun i => P.metric (σ (r i)) s) (fun k => (K (b k)).lim.metric s) ub db ib gb g
    (fun k => (sg k).2.1) (fun k => (sg k).2.2)
  refine ⟨off,ψ,cap,en,sm,bound,?_⟩
  intro x xs S conv hst μ ν
  let A₀ j := (K (a j)).lim.slice ⟨s,interior_subset (ha j)⟩
  let B₀ k := (K (b k)).lim.slice ⟨s,interior_subset (hb k)⟩
  have jq j := jets (a j) (ha j) (pa j) r strict (ua j) (.of_forall (ar j))
  have kq k := jets (b k) (hb k) (pb k) r strict (ub k) (.of_forall (br k))
  let step (d i : ℕ) := i+(off-d)
  have mono d : StrictMono (step d) := fun _ _ lt => Nat.add_lt_add_right lt _
  have dm i : step od (i+od) = r i := by dsimp [step,r,off]; omega
  have mm i : step om (i+om) = r i := by dsimp [step,r,off]; omega
  have dj := dir (step od) (mono od)
  have mj := mix (step om) (mono om)
  rw [show (fun i => step od (i+od)) = r from funext dm] at dj
  rw [show (fun i => step om (i+om)) = r from funext mm] at mj
  have sy := strict.tendsto_atTop.eventually sY
  have ie : Injective e := (SliceManifold.injective_toSlice s.2).comp Subtype.val_injective
  have coordinate (j : ι) (hj : s.val ∈ interior (K j).lim.times) (q : (K j).lim.Carrier) :
      e.extend (u ∘ e) 0 ((K j).lim.slice ⟨s,interior_subset hj⟩ q) =
        u ((K j).lim.slice ⟨s,interior_subset hj⟩ q) := by
    obtain ⟨v,_,_,_,eqn⟩ := P.original_whole_chart_in_native_slice σ K s j hj q
    rw [← eqn q,ie.extend_apply]
    rfl
  constructor
  · intro χ cχ
    have cv := mj s hb pb ub (fun k => .of_forall (br k)) db ib g (fun k => (sg k).2.1)
      (fun k => (sg k).2.2) (fun i => Y (r i)) (fun k => u ∘ B₀ k)
      (sy.mono fun _ hi => hi.continuous)
      (fun k => closedLine_locally_uniform_of_slice_jets _ _ (kq k).2) χ cχ x xs S conv hst
    have recovery := closedChart_finite_mixed_seed_recovery e ie B₀
      (fun k => (K (b k)).lim.injective_slice _) f (u ∘ e) g (fun k => u ∘ B₀ k) χ recover
      (fun k z => (coordinate (b k) (hb k) z).symm)
    exact cv.mono_right (congrArg (fun a : (R none).flow.Slice s → ℝ =>
      𝓝 (∫ z, a z ∂μ)) (funext recovery)).le
  · have cv := dj s ha hb pa pb ua ub (fun j => .of_forall (ar j)) (fun k => .of_forall (br k))
      da ia db ib ga w (fun j => (sw j).2.1) (fun j => (sw j).2.2) g
      (fun k => (sg k).2.1) (fun k => (sg k).2.2) (fun i => Y (r i)) sy (fun j => u ∘ A₀ j)
      (fun j => (jq j).1) (fun j => (jq j).2) x xs S conv hst part
    let : IsProbabilityMeasure μ :=
      ((R none).flow.kernelProbability s x.time hst.le x.point).property
    have recovery := P.original_partition_sum_eq_native_absolute_directional σ K s a b ha hb pa pb w
      (fun j => (sw j).2.1) (fun j => (sw j).2.2) g (fun k => (sg k).2.2)
      (fun j => u ∘ A₀ j) (u ∘ e) f su sf recover (fun j => coordinate (a j) (ha j)) part
    exact cv.mono_right (congrArg (fun z : ℝ => 𝓝 z) (recovery.2 μ)).le

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
