/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartCoreCover
import RicciFlow.VolumeDichotomy.ClosedRegularChartUnionMass
import RicciFlow.VolumeDichotomy.ClosedRegularHeatCollar
import RicciFlow.VolumeDichotomy.ClosedRegularKernelCore

/-! # Initial energy of a zero regular trace on the original transition row

Bamler III v2, Theorem 15.28(d). Choose disjoint chart compacts on the
initial slice, transport them over a common interval and use the same
backward kernel to estimate their complement.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u

private theorem finite_chart_right_band {h : ℝ} (F : MetricFlow.{u} (Iio h))
    {ι : Type*} [Finite ι] (φ : ι → F.RegularChart) {s T : Iio h} (hsT : s < T)
    (ht : ∀ j, (s : ℝ) ∈ (φ j).openTimes) :
    ∃ d : ℝ, (s : ℝ) < d ∧ d < T ∧ ∀ j, Icc (s : ℝ) d ⊆ (φ j).openTimes := by
  have ho (j : ι) : (φ j).openTimes ∈ 𝓝 (s : ℝ) := by
    have hj := (φ j).openTimes_mem_nhdsWithin s (ht j)
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds s.2)] at hj
  have hf := eventually_all.mpr ho
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hf (Iio_mem_nhds (show (s : ℝ) < T from hsT)))
  obtain ⟨d, hsd, hdr⟩ := exists_between hr
  refine ⟨d, hsd, (hsub ⟨hl.trans hsd, hdr⟩).2, ?_⟩
  exact fun j t ht => (hsub ⟨hl.trans_le ht.1, ht.2.trans_lt hdr⟩).1 j

/-- The weighted energy of a bounded regular function with zero initial
trace tends to zero along the closed right interval. Every compact mass
in the proof is computed with the original kernel from the fixed pole. -/
theorem original_regular_energy_tendsto_zero {h : ℝ} (F : MetricFlow.{u} (Iio h))
    (s T : Iio h) (hsT : s < T) (p : F.Slice T) (u : F.SpaceTime → ℝ)
    (hu : ContinuousOn u {w | s ≤ w.time ∧ F.HasLocalDimension w 4})
    (hz : ∀ x, F.HasLocalDimension ⟨s, x⟩ 4 → u ⟨s, x⟩ = 0)
    (hcore : ∀ a < (1 : ℝ), ∃ B : Set (F.Slice s), IsCompact B ∧
      (∀ x ∈ B, F.HasLocalDimension ⟨s, x⟩ 4) ∧ a < (F.kernel s T hsT.le p).real B)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w, s ≤ w.time → F.HasLocalDimension w 4 → u w ^ 2 ≤ B) :
    let r (t : Icc (s : ℝ) (T : ℝ)) : Iio h := ⟨t, t.2.2.trans_lt T.2⟩
    Tendsto (fun t : Icc (s : ℝ) (T : ℝ) =>
      ∫ y in {y | F.HasLocalDimension ⟨r t, y⟩ 4}, u ⟨r t, y⟩ ^ 2 ∂F.kernel (r t) T t.2.2 p)
      (𝓝 ⟨(s : ℝ), le_rfl, hsT.le⟩) (𝓝 0) := by
  classical
  intro r
  let J := Icc (s : ℝ) (T : ℝ)
  let s₀ : J := ⟨s, le_rfl, hsT.le⟩
  let μ (t : J) := F.kernel (r t) T t.2.2 p
  let (t : J) : IsProbabilityMeasure (μ t) := (F.kernelProbability (r t) T t.2.2 p).property
  apply regularHeat_kernel_energy_tendsto_zero_of_compact_cores F (𝓝 s₀) r T (fun t => t.2.2) p
    (fun t y => u ⟨r t, y⟩) hB (fun t y hy => hb _ t.2.1 hy)
  · intro t
    let U := {y | F.HasLocalDimension ⟨r t, y⟩ 4}
    have hc : ContinuousOn (fun y => u ⟨r t, y⟩ ^ 2) U := by
      apply ContinuousOn.pow
      have hacc := isLeftAccumulationTime_of_ordConnected ordConnected_Iio (r t) (exists_lt (r t))
      exact hu.comp (F.continuous_sliceInclusion (r t) hacc).continuousOn
        (fun y hy => ⟨t.2.1, hy⟩)
    change IntegrableOn _ U (μ t)
    apply Integrable.of_bound
      (hc.aestronglyMeasurable (isOpen_four_regular_slice F _).measurableSet) B
    filter_upwards [ae_restrict_mem (μ := μ t) (isOpen_four_regular_slice F (r t)).measurableSet]
      with y hy
    change ‖u ⟨r t, y⟩ ^ 2‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hb _ t.2.1 hy
  · intro η hη
    obtain ⟨A, hA, hreg, hmass⟩ := hcore (1 - η) (sub_lt_self _ hη)
    obtain ⟨n, φ, hdim, ht, K, hK, hdis, hbig⟩ :=
      exists_disjoint_four_regular_chart_cores F s (μ s₀) A hA hreg hmass
    obtain ⟨d, hsd, hdT, hφ⟩ := finite_chart_right_band F φ hsT ht
    let J' := Icc (s : ℝ) d
    let a : J' := ⟨s, le_rfl, hsd.le⟩
    have hsmall (j : Fin n) := regular_chart_eventually_small_on_compact F (φ j) (hdim j)
      (fun _ ht' => hφ j ht') s a.2 (fun _ ht' => ht'.1) u hu (K j) (hK j)
      (fun x _ => hz _ ⟨φ j, hdim j, (ht j).2, (x, ⟨s, (ht j).1⟩), rfl⟩) hη
    have hm := (regular_charts_tendsto_kernel_real_union F (⟨T, p⟩ : F.SpaceTime)
      hsd.le hdT φ (fun j _ ht' => hφ j ht') K hK hdis).eventually (Ioi_mem_nhds hbig)
    let P (t : ℝ) := ∀ ht' : t ∈ J, ∃ L : Set (F.Slice (r ⟨t, ht'⟩)), IsCompact L ∧
      1 - (μ ⟨t, ht'⟩).real L ≤ η ∧ ∀ y ∈ L, F.HasLocalDimension ⟨r ⟨t, ht'⟩, y⟩ 4 →
        u ⟨r ⟨t, ht'⟩, y⟩ ^ 2 ≤ η
    have he : ∀ᶠ t : J' in 𝓝 a, P t := by
      filter_upwards [hm, eventually_all.mpr hsmall] with t hmass hval
      intro ht'
      let S (j : Fin n) := (φ j).slice ⟨t, (hφ j t.2).1⟩ '' K j
      refine ⟨⋃ j, S j, isCompact_iUnion (fun j => (hK j).image ((φ j).continuous_slice _)), ?_, ?_⟩
      · change 1 - (μ ⟨t, ht'⟩).real (⋃ j, S j) ≤ η
        change 1 - η < (μ ⟨t, ht'⟩).real (⋃ j, S j) at hmass
        linarith
      · intro y hy _
        obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp hy
        exact (hval j x hx).le
    have he' := (eventually_nhds_subtype_iff J' a P).mp he
    change ∀ᶠ t in 𝓝[Icc (s : ℝ) d] (s : ℝ), P t at he'
    rw [nhdsWithin_Icc_eq_nhdsGE hsd] at he'
    have ha : ∀ᶠ t : J in 𝓝 s₀, P t := (eventually_nhds_subtype_iff J s₀ P).mpr (by
      change ∀ᶠ t in 𝓝[Icc (s : ℝ) (T : ℝ)] (s : ℝ), P t
      rwa [nhdsWithin_Icc_eq_nhdsGE (show (s : ℝ) < T from hsT)])
    exact ha.mono fun t ht' => ht' t.2

/-- Vanishing of the right-hand initial energy for every bounded, continuous regular
trace based at this terminal pole. -/
def HasZeroRegularInitialKernelEnergy {h : ℝ} (F : MetricFlow.{u} (Iio h))
    (s T : Iio h) (hsT : s < T) (p : F.Slice T) : Prop :=
    ∀ u : F.SpaceTime → ℝ, ContinuousOn u {w | s ≤ w.time ∧ F.HasLocalDimension w 4} →
      (∀ x, F.HasLocalDimension ⟨s, x⟩ 4 → u ⟨s, x⟩ = 0) →
      ∀ B : ℝ, 0 ≤ B → (∀ w, s ≤ w.time → F.HasLocalDimension w 4 → u w ^ 2 ≤ B) →
      let r (t : Icc (s : ℝ) (T : ℝ)) : Iio h := ⟨t, t.2.2.trans_lt T.2⟩
      Tendsto (fun t : Icc (s : ℝ) (T : ℝ) => ∫ y in {y | F.HasLocalDimension ⟨r t, y⟩ 4},
        u ⟨r t, y⟩ ^ 2 ∂F.kernel (r t) T t.2.2 p) (𝓝 ⟨(s : ℝ), le_rfl, hsT.le⟩) (𝓝 0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The actual closed presentation and its singular-dimension bound supply
the initial cores for every terminal pole, including singular poles. -/
theorem ClosedNoncollapsedLimitPresentation.regular_energy_tendsto_zero
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (s T : Iio h) (hsT : s < T) (p : (closedLimitStrictPast Q full).Slice T) :
    HasZeroRegularInitialKernelEnergy (closedLimitStrictPast Q full) s T hsT p := by
  let F := closedLimitStrictPast Q full
  intro u hu hz B hB hb
  have hcore : ∀ a < (1 : ℝ), ∃ B : Set (F.Slice s), IsCompact B ∧
      (∀ x ∈ B, F.HasLocalDimension ⟨s, x⟩ 4) ∧ a < (F.kernel s T hsT.le p).real B := by
    intro a ha
    let μ := F.kernel s T hsT.le p
    let : IsProbabilityMeasure μ := (F.kernelProbability s T hsT.le p).property
    obtain ⟨K, hreg, hK, hmass⟩ := P.exists_regular_compact_kernel_core hdim full hH hd s T hsT p
      (ENNReal.ofReal (max a 0)) (ENNReal.ofReal_lt_one.mpr (max_lt ha zero_lt_one))
    exact ⟨K, hK, fun _ hx => hreg hx, (le_max_left a 0).trans_lt
      ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right _ _) (measure_ne_top μ K)).mp hmass)⟩
  exact original_regular_energy_tendsto_zero F s T hsT p u hu hz hcore hB hb

end RicciFlow.VolumeDichotomy
