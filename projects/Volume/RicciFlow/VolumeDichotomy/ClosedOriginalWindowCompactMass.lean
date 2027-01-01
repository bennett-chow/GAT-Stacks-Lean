/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowChartDensity
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPhysicalMetric
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity

/-! # Compact-mass comparisons on the prescribed open-window atlas

Every open subdomain containing the test point uses the original spatial
maps. Its measure is the restriction of the same limit pair's distinguished
probability. The row threshold works over the whole convergence chart.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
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

/-- One late tail of the given extraction gives PR 6's exact compact-mass
comparison, at every interior time and on any open subdomain of this member.
The output records the actual row and physical slice map of each comparison. -/
theorem original_window_compact_mass_on_prescribed_maps {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    ∃ o : ℕ, ∀ t (ht : t ∈ interior K.lim.times), ∀ (W : Opens K.lim.Carrier) (x : W),
      let τ : R.times := ⟨t, K.lim.times_subset (interior_subset ht)⟩
      let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
      ∃ c : RegularSliceComparison (K.lim.metric t) x.val (fun i => P.metric i t)
          (P.sliceKernel t) (fun B => μ.real (K.lim.slice ⟨t, interior_subset ht⟩ '' B)),
        c.domain = W ∧ c.seq = (fun i => σ (i + o)) ∧
          ∀ i, ∃ hi : t ∈ (K.chart (i + o)).times, ∀ y : c.domain,
            c.embed i y = ((K.chart (i + o)).slice ⟨t, hi⟩ (K.toCarrier (i + o) y.val)).val := by
  classical
  intro R
  obtain ⟨o, ho⟩ := eventually_atTop.mp (P.original_window_physical_pullback_metric
    hbh htimes σ hσ K)
  refine ⟨o, ?_⟩
  intro t ht W x τ μ
  let : Nonempty W := ⟨x⟩
  let : BorelSpace K.lim.Carrier := ⟨rfl⟩
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) W.isOpen)
  let s (i : ℕ) := i + o
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h o
  let row (i : ℕ) := (ho (s i) (Nat.le_add_left o i)).choose_spec t (interior_subset ht)
  let e (i : ℕ) (y : W) : N :=
    ((K.chart (s i)).slice ⟨t, (row i).choose⟩ (K.toCarrier (s i) y.val)).val
  let hd (i : ℕ) := ((row i).choose_spec W).choose
  have hm : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ (s i)) t) (e i) (hd i))
      ((K.lim.metric t).restrictOpen W) ((K.lim.metric t).restrictOpen W) := by
    intro C hC j η hη
    apply eventually_atTop.mp
    have hs₀ : Icc t t ⊆ K.lim.times := by
      simpa only [Icc_self, singleton_subset_iff] using interior_subset ht
    have bnd := K.metric_tendsto (Subtype.val '' C) (hC.image continuous_subtype_val) t t hs₀ j η hη
    filter_upwards [hs.tendsto_atTop.eventually bnd] with i hi
    rw [((row i).choose_spec W).choose_spec.2, metricDerivNormSupOn_restrictOpen]
    obtain ⟨_, hsmall⟩ := hi
    exact hsmall t ⟨le_rfl, le_rfl⟩
  have hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  have ho' : t ∈ K.lim.openTimes := ⟨interior_subset ht,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  have hw : t ∈ Ioo a b := (htimes none).le τ.2
  have hth := hw.2.trans_le hbh
  have hmax : ¬ IsGreatest R.times t := by
    obtain ⟨q, htq, hqb⟩ := exists_between hw.2
    exact fun H => htq.not_ge (H.2 ((htimes none).ge ⟨hw.1.trans htq, hqb⟩))
  let ι := K.lim.slice ⟨t,interior_subset ht⟩
  let v (y : K.lim.Carrier) := nonterminalDensity hI R.conjugate
    (K.lim.toSpaceTime (y, ⟨t,interior_subset ht⟩))
  have hdens := P.original_window_actual_density_converges hbh htimes σ hσ K
  have restrict := tendstoLocallyUniformlyOn_univ.mp
    (hdens.comp (fun y : W => (t,y.val)) (fun _ _ => ht)
      (continuous_const.prodMk continuous_subtype_val).continuousOn)
  have hden : TendstoLocallyUniformly (fun i y => P.sliceKernelDensity t (σ (s i)) (e i y))
      (fun y : W => v y.val) atTop := by
    intro U hU y
    obtain ⟨B, hB, hclose⟩ := restrict U hU y
    refine ⟨B, hB, ?_⟩
    filter_upwards [hs.tendsto_atTop.eventually hclose] with i hi z hz
    simpa only [Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left (row i).choose,
      dite_eq_left (interior_subset ht), id_eq, e, v, R, hI, Option.map_none] using hi z hz
  have hι := K.lim.measurableEmbedding_slice_of_sigmaCompact (interior_subset ht)
  let c := RegularSliceComparison.of_density (K.lim.metric t) x.val W x.property
    (fun i => P.metric i t) (P.sliceKernel t) (σ ∘ s) (hσ.comp hs) e hd
    (fun i => ((row i).choose_spec W).choose_spec.1) hm (P.sliceKernelDensity t)
    (fun y : W => v y.val) (fun i => P.sliceKernel_eq_withDensity hth _)
    ((P.eventually_continuous_sliceKernelDensity hth _ (hσ.comp hs)).mono fun i h =>
      h.comp (hd i).contMDiff.continuous) hden μ ι
    (hι.comp (W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel W)))
    (comap_chart_density_on_open (K.lim.metric t) W μ hι (fun y => ENNReal.ofReal (v y))
      (comap_eq_withDensity_nonterminalDensity hI R.conjugate K.lim ho' hmax))
  exact ⟨c, rfl, rfl, fun i => ⟨(row i).choose, fun _ => rfl⟩⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
