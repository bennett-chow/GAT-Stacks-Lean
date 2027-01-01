/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartBandDefect
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPhysicalMetric
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowDensityFloor

/-! # Vanishing energy on the prescribed spacetime atlas

A nonnegative closed-source observable with vanishing global spacetime energy
has zero continuous chart limit. The metric, density, and points used in the
two Fatou arguments come from the same original chart and row.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 850000 in
-- The comparison transports varying dependent slice maps, metrics and chart measures together.
/-- A vanishing global energy on the original closed rows detects defects on
any given atlas member, along any further extraction. No density, metric or
measure comparison is required in addition to the prescribed chart. -/
theorem original_window_defect_eq_zero {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {l r : ℝ} (hr : r < h)
    {J : Set ℝ} (hJ : IsOpen J) (hb : J ⊆ Icc l r) (ht : J ⊆ K.lim.times)
    (A : ℕ → ℝ → N → ℝ) (ha : ∀ i t x, 0 ≤ A i t x)
    (hac : ∀ᶠ i in atTop, ContinuousOn (uncurry (A i)) (Icc l r ×ˢ univ))
    (v : ℝ → W → ℝ) (hv : ContinuousOn (uncurry v) (J ×ˢ univ))
    (hval : ∀ t ∈ J, ∀ x : W, Tendsto (fun i => pullFun (K.chart (τ i)) (K.toCarrier (τ i))
      (fun z => A i z.time z.point.val) (t, x.val)) atTop (𝓝 (v t x)))
    (hz : Tendsto (fun i => ∫⁻ t in Icc l r, ∫⁻ x, ENNReal.ofReal (A i t x)
      ∂P.sliceKernel t (σ (τ i))) atTop (𝓝 0)) : ∀ t ∈ J, ∀ x, v t x = 0 := by
  classical
  obtain ⟨o, ho⟩ := eventually_atTop.mp (hτ.tendsto_atTop.eventually
    (P.original_window_physical_pullback_metric hbh htimes σ hσ K))
  let s (i : ℕ) := i + o
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h o
  let κ := τ ∘ s
  have hκ : StrictMono κ := hτ.comp hs
  have H (i : ℕ) := (ho (s i) (Nat.le_add_left o i)).choose_spec
  have hmem (t : ℝ) (ht' : t ∈ J) (i : ℕ) : t ∈ (K.chart (κ i)).times :=
    (H i t (ht ht')).choose
  let chartMap (t : ℝ) (i : ℕ) (ht' : t ∈ (K.chart (κ i)).times) (x : W) : N :=
    ((K.chart (κ i)).slice ⟨t, ht'⟩ (K.toCarrier (κ i) x.val)).val
  let e (t : ℝ) (i : ℕ) : W → N :=
    if h' : t ∈ J then chartMap t i (hmem t h' i) else fun _ => P.pole 0
  have emap (t : ℝ) (ht' : t ∈ J) (i : ℕ) : e t i = chartMap t i (hmem t ht' i) :=
    dite_eq_left ht'
  have E' (t : ℝ) (ht' : t ∈ J) (i : ℕ) := (H i t (ht ht')).choose_spec W
  have hd (t : ℝ) (ht' : t ∈ J) (i : ℕ) :
      IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ (e t i) := by
    rw [emap t ht' i]
    exact (E' t ht' i).choose
  let m (t : ℝ) := (K.lim.metric t).restrictOpen W
  let R := restrictFamily P.poleRows (Ioo a b) none
  have hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  let w := pullFun K.lim id (nonterminalDensity hI R.conjugate)
  have hint (t : ℝ) (hjt : t ∈ J) : t ∈ interior K.lim.times :=
    interior_mono ht (hJ.interior_eq.ge hjt)
  have hden := P.original_window_actual_density_converges hbh htimes σ hσ K
  suffices H : ∀ t ∈ J, ∀ x ∈ (univ : Set W), v t x = 0 from
    fun t ht' x => H t ht' x (mem_univ x)
  apply P.original_chart_defect_eq_zero_on_band hr hJ hb isOpen_univ (σ ∘ κ) (hσ.comp hκ) e hd
    _ m _ (fun i => A (s i)) (fun i => ha (s i)) (hs.tendsto_atTop.eventually hac)
    v (fun t x => w (t, x.val)) hv _ _ _ _ (hz.comp hs.tendsto_atTop)
  · intro t ht' i
    rw [emap t ht' i]
    exact (E' t ht' i).choose_spec.1
  · intro t ht' D hD j η hη
    apply eventually_atTop.mp
    have hs₀ : Icc t t ⊆ K.lim.times := by simpa only [Icc_self, singleton_subset_iff] using ht ht'
    have bound := K.metric_tendsto (Subtype.val '' D) (hD.image continuous_subtype_val)
      t t hs₀ j η hη
    filter_upwards [hκ.tendsto_atTop.eventually bound] with i hi
    obtain ⟨_, hmetric⟩ := hi
    have pullCongr {φ ψ : W → N} (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
        (hφ : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ φ)
        (hψ : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ ψ) (h : φ = ψ) :
        localPullMetric G φ hφ = localPullMetric G ψ hψ := by subst ψ; rfl
    let G := P.metric (σ (κ i)) t
    let g₀ := K.lim.metric t
    let g' := localPullMetric ((K.chart (κ i)).metric t) (K.toCarrier (κ i))
      (ho (s i) (Nat.le_add_left o i)).choose
    have heq : localPullMetric G (e t i) (hd t ht' i) = g'.restrictOpen W :=
      (pullCongr G (hd t ht' i) (E' t ht' i).choose (emap t ht' i)).trans
        (E' t ht' i).choose_spec.2
    have hnorm := congrArg (fun g => metricDerivNormSupOn D j g (g₀.restrictOpen W)
      (g₀.restrictOpen W)) heq
    exact lt_of_eq_of_lt (hnorm.trans (metricDerivNormSupOn_restrictOpen g' g₀ g₀ W D j))
      (hmetric t ⟨le_rfl, le_rfl⟩)
  · intro t ht' x _
    apply ((hval t ht' x).comp hs.tendsto_atTop).congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only [Function.comp_apply]
    rw [emap t ht' i]
    change pullFun (K.chart (κ i)) (K.toCarrier (κ i)) _ (t, x.val) = _
    simp only [SmoothConvergence.pullFun, dite_eq_left (hmem t ht' i),
      RegularChart.toSpaceTime_time, RegularChart.toSpaceTime_point, chartMap]
  · intro t ht' x _
    apply ((hden.tendsto_at (a := (t,x.val)) (hint t ht')).comp hκ.tendsto_atTop).congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only [Function.comp_apply]
    rw [emap t ht' i]
    exact dite_eq_left (hmem t ht' i)
  · intro t ht' x _
    have hc : ContinuousAt (fun y : W => (t,y.val)) x :=
      (continuous_const.prodMk continuous_subtype_val).continuousAt
    have hw : ContinuousAt w (t,x.val) :=
      RegularChart.continuousAt_pullFun_nonterminalDensity hI R.conjugate K.lim (hint t ht')
    have comp := ContinuousAt.comp (f := fun y : W => (t,y.val)) (x := x) hw hc
    exact comp.continuousWithinAt
  · intro t ht' x _
    obtain ⟨c, hc, hlow, _⟩ := closedRegularChart_eventual_positive_density R hI K.lim _
      hden {(t,x.val)} isCompact_singleton (fun z hz => by
        obtain rfl := mem_singleton_iff.mp hz
        exact hint t ht')
    exact hc.trans_le (hlow _ (mem_singleton _))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
