/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitBaseChangeRicciChildren
import RicciFlow.Bamler.Structure.CentredBaseChangeFlowIsometryChildren
import RicciFlow.Bamler.Structure.Thm1560RicciFlatKernelProof
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling

/-! # The generic Ricci transport child K2 (`CentredRegularRicciTransportStatement`)

Bamler II, arXiv:2008.09298v2, Definition 9.11 and Theorem 9.12 (the regular part and its charts
are intrinsic), used in Bamler III, arXiv:2009.03243v2, proof of `Lem_improve_rrm_10`.

`centredRegularRicciTransport_of_children` proves the frozen
`CentredRegularRicciTransportStatement` (K2) by carrying a regular chart `c` of `R` through
the base-change isometry to a regular chart of `R'`:

1. restrict `c` to the open window `t < -1/2` (`RegularChart.restrictFlowTime`, proved);
2. carry it through the flow isometry (`RegularChart.mapFlowIsometry`, proved);
3. undo the time shift of `parabolicRescale 1 (-1/2)` (`unshiftChart`, built here);
4. lift it from `R'_{< 0}` to `R'` (`RegularChart.liftTimeRestrictionOfLeftAccumulation`,
   proved).

The chart obtained has the carrier of `c`, times `c.times ∩ (-∞, -1/2)` shifted by `+1/2`, and
metric `σ ↦ c.metric (σ - 1/2)`. A regular point `c(q, s)` with `s < -1/2` has `s` interior in
`c.times` (`mem_interior_times_of_regularPart`), so `(q, s + 1/2)` is at an interior time of the
new chart, hence regular; the hypothesis on `R'` gives `Ric(c.metric s) q = 0`.

Step 3 needs the time shift of a regular chart. Its Ricci flow field is proved here
(`isRicciFlowOn_comp_add_const`); its three remaining fields are stated as the children below and
all three are proved in this file, so `centredRegularRicciTransport` closes K2 outright:

* `ShiftSpaceTimeHomeomorphStatement` (natural topology of the time shift), proved by
  `shiftSpaceTimeHomeomorphStatement`;
* `ShiftChartHeatStatement` (condition (4) under the time shift), proved by
  `shiftChartHeatStatement`;
* `ShiftChartConjugateStatement` (condition (5) under the time shift), proved by
  `shiftChartConjugateStatement`.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, Box210 nullity, fixed-time nullity,
`prop161_frontier` or `cor162_canonical_frontier`; all three are generic statements about one
metric flow and its shift by `parabolicRescale 1 t₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlow Topology
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Time shift of a smooth Ricci flow (proved) -/

section RicciShift

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [IM.Boundaryless]

/-- **A smooth Ricci flow shifted in time** is a smooth Ricci flow on the shifted times. -/
theorem isRicciFlowOn_comp_add_const {g : ℝ → SmoothRiemannianMetric IM M} {J : Set ℝ}
    (h : RicciFlow.Geometry.IsRicciFlowOn g J) (t₀ : ℝ) :
    RicciFlow.Geometry.IsRicciFlowOn (fun τ => g (τ + t₀)) ((· + t₀) ⁻¹' J) where
  locallySmooth a ha b hb hab := by
    intro p hp
    obtain ⟨U, hU, l, hl, hlg⟩ := h.locallySmooth (a + t₀) ha (b + t₀) hb (by linarith)
      (p.1 + t₀, p.2) ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
    let T : ℝ × M → ℝ × M := fun z => (z.1 + t₀, z.2)
    have hT : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞ T :=
      ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    refine ⟨T ⁻¹' U, hT.continuous.continuousAt.preimage_mem_nhds hU, fun z => l (T z), ?_, ?_⟩
    · exact hl.comp hT.contMDiffOn (mapsTo_preimage T U)
    · intro z hz hzI
      exact hlg (T z) hz ⟨⟨by linarith [hzI.1.1], by linarith [hzI.1.2]⟩, trivial⟩
  equation t ht x v w := by
    have h1 := h.equation (t + t₀) ht x v w
    have h2 := h1.scomp t ((hasDerivAt_id t).add_const t₀).hasDerivWithinAt
      (mapsTo_preimage (· + t₀) J)
    simpa [Function.comp_def] using h2

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [IM.Boundaryless] in
/-- The time shift `(t, y) ↦ (t + t₀, y)` of `ℝ × M` is smooth. -/
theorem contMDiff_shiftTime (t₀ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞ (fun z : ℝ × M => (z.1 + t₀, z.2)) :=
  ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

omit [T2Space M] [IM.Boundaryless] in
/-- **A classical heat solution shifted in time** solves the heat equation of the shifted
metrics. -/
theorem isHeatOn_comp_add_const {g : ℝ → SmoothRiemannianMetric IM M} {w : ℝ → M → ℝ}
    {a b t₀ : ℝ} (hab : a ≤ b)
    (h : IsHeatOn (RealTimeInterval.closed (a + t₀) (b + t₀) (by linarith))
      (leviCivitaFamily g) w) :
    IsHeatOn (RealTimeInterval.closed a b hab) (leviCivitaFamily fun τ => g (τ + t₀))
      (fun τ y => w (τ + t₀) y) := by
  have hT := contMDiff_shiftTime (IM := IM) (M := M) t₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : MapsTo (fun z : ℝ × M => (z.1 + t₀, z.2)) (Ioo a b ×ˢ univ)
        (Ioo (a + t₀) (b + t₀) ×ˢ univ) :=
      fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, trivial⟩
    exact h.jointSmooth.comp hT.contMDiffOn hm
  · have hm : MapsTo (fun z : ℝ × M => (z.1 + t₀, z.2)) (Icc a b ×ˢ univ)
        (Icc (a + t₀) (b + t₀) ×ˢ univ) :=
      fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, trivial⟩
    exact h.jointCont.comp hT.continuous.continuousOn hm
  · intro t ht
    have ht' : t ∈ Icc a b := ht
    exact h.sliceSmooth (t + t₀) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  · intro t ht x
    have ht' : t ∈ Ioo a b := ht
    exact (h.equation (t + t₀) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ x).comp_add_const t t₀

omit [T2Space M] [IM.Boundaryless] in
/-- The trace of the time derivative of the shifted metrics is the shifted trace. -/
theorem traceTimeDerivMetric_comp_add_const (g : ℝ → SmoothRiemannianMetric IM M)
    (t₀ t : ℝ) (x : M) :
    traceTimeDerivMetric IM (fun τ => g (τ + t₀)) t x = traceTimeDerivMetric IM g (t + t₀) x := by
  have h : (fun i j => deriv (fun s =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := IM) (g (s + t₀)) x x i j) t) =
      fun i j => deriv (fun s =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := IM) (g s) x x i j)
          (t + t₀) := by
    funext i j
    exact deriv_comp_add_const
      (fun s => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := IM) (g s) x x i j)
      t₀ t
  rw [traceTimeDerivMetric_eq, traceTimeDerivMetric_eq, h]

omit [T2Space M] [IM.Boundaryless] in
/-- **A classical conjugate heat solution shifted in time** solves the conjugate heat equation
of the shifted metrics. -/
theorem isConjugateHeatOn_comp_add_const {g : ℝ → SmoothRiemannianMetric IM M}
    {w : ℝ → M → ℝ} {a b t₀ : ℝ} (h : IsConjugateHeatOn g (a + t₀) (b + t₀) w) :
    IsConjugateHeatOn (fun τ => g (τ + t₀)) a b (fun τ y => w (τ + t₀) y) := by
  have hT := contMDiff_shiftTime (IM := IM) (M := M) t₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : MapsTo (fun z : ℝ × M => (z.1 + t₀, z.2)) (Ioo a b ×ˢ univ)
        (Ioo (a + t₀) (b + t₀) ×ˢ univ) :=
      fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, trivial⟩
    exact h.jointSmooth.comp hT.contMDiffOn hm
  · have hm : MapsTo (fun z : ℝ × M => (z.1 + t₀, z.2)) (Icc a b ×ˢ univ)
        (Icc (a + t₀) (b + t₀) ×ˢ univ) :=
      fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, trivial⟩
    exact h.jointCont.comp hT.continuous.continuousOn hm
  · intro t ht
    exact h.sliceSmooth (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht x
    rw [traceTimeDerivMetric_comp_add_const]
    exact (h.equation (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x).comp_add_const t t₀

end RicciShift

/-! ## The time shift of a metric flow -/

section Shift

variable {I : Set ℝ}

/-- The spacetime map of the time shift: a point of `H.parabolicRescale 1 t₀` at time `t'` is
the same point of `H` at the original time `t' - t₀`. -/
def shiftSpaceTime (H : MetricFlow.{u} I) (t₀ : ℝ) :
    (H.parabolicRescale 1 t₀).SpaceTime → H.SpaceTime :=
  fun x => ⟨parabolicPreTime x.time, (H.parabolicRescaleEquiv 1 t₀ x.time).symm x.point⟩

/-- Relabelling the time of a spacetime point along an equality of times. -/
theorem spaceTime_mk_sliceCongr (H : MetricFlow.{u} I) {s t : I} (h : s = t) (x : H.Slice s) :
    (⟨t, H.sliceCongr h x⟩ : H.SpaceTime) = ⟨s, x⟩ := by
  subst h
  rfl

variable {H : MetricFlow.{u} I} {t₀ : ℝ}

/-- The times of the unshifted chart: `τ` with `τ + t₀` a chart time. -/
def shiftChartTimes (d : (H.parabolicRescale 1 t₀).RegularChart) : Set ℝ :=
  (· + t₀) ⁻¹' d.times

theorem shiftChartTimes_subset (d : (H.parabolicRescale 1 t₀).RegularChart) :
    shiftChartTimes d ⊆ I := by
  intro τ hτ
  have h : (τ + t₀ - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ I := d.times_subset hτ
  simpa using h

theorem shiftChart_preTime_eq (d : (H.parabolicRescale 1 t₀).RegularChart)
    (τ : shiftChartTimes d) :
    parabolicPreTime (⟨(τ : ℝ) + t₀, d.times_subset τ.2⟩ : parabolicTimes I 1 t₀) =
      ⟨τ, shiftChartTimes_subset d τ.2⟩ :=
  Subtype.ext (by simp)

/-- The slice maps of the unshifted chart. -/
def shiftChartSlice (d : (H.parabolicRescale 1 t₀).RegularChart) (τ : shiftChartTimes d)
    (y : d.Carrier) : H.Slice ⟨τ, shiftChartTimes_subset d τ.2⟩ :=
  H.sliceCongr (shiftChart_preTime_eq d τ)
    ((H.parabolicRescaleEquiv 1 t₀ _).symm (d.slice ⟨(τ : ℝ) + t₀, τ.2⟩ y))

/-- The time shift `τ ↦ τ + t₀` between the chart times. -/
def shiftChartTimesHomeomorph (d : (H.parabolicRescale 1 t₀).RegularChart) :
    shiftChartTimes d ≃ₜ d.times where
  toFun τ := ⟨τ + t₀, τ.2⟩
  invFun τ' := ⟨τ' - t₀, show (τ' : ℝ) - t₀ + t₀ ∈ d.times by simp⟩
  left_inv τ := Subtype.ext (by simp)
  right_inv τ' := Subtype.ext (by simp)
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

/-- Condition (4) of Definition 9.11 for the unshifted chart data. -/
def ShiftChartHeat (d : (H.parabolicRescale 1 t₀).RegularChart) : Prop :=
  ∀ (J : Set ℝ) (hJ : J ⊆ shiftChartTimes d), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
    ∀ u : (H.restrict (hJ.trans (shiftChartTimes_subset d))).HeatFlow,
      (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
    ∀ v : ℝ → d.Carrier → ℝ,
      (∀ (t : ℝ) (ht : t ∈ J) (y : d.Carrier),
        v t y = u.value ⟨t, ht⟩ (shiftChartSlice d ⟨t, hJ ht⟩ y)) →
      ∀ c ∈ J, ∀ b ∈ J, ∀ hcb : c ≤ b,
        IsHeatOn (RealTimeInterval.closed c b hcb)
          (leviCivitaFamily fun τ => d.metric (τ + t₀)) v

/-- Condition (5) of Definition 9.11 for the unshifted chart data. -/
def ShiftChartConjugate (d : (H.parabolicRescale 1 t₀).RegularChart) : Prop :=
  ∀ (J : Set ℝ) (hJ : J ⊆ shiftChartTimes d), J.OrdConnected → (∀ s ∈ J, ∃ t ∈ J, s < t) →
    ∀ μ : (H.restrict (hJ.trans (shiftChartTimes_subset d))).ConjugateHeatFlow,
    ∃ v : ℝ → d.Carrier → ℝ, (∀ t ∈ J, ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ J),
        Measure.comap (shiftChartSlice d ⟨t, hJ ht⟩) (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 d.dim) d.Carrier (d.metric (t + t₀))).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c ∈ J, ∀ b ∈ J, c ≤ b → IsConjugateHeatOn (fun τ => d.metric (τ + t₀)) c b v

/-- **The unshifted chart**: a regular chart of `H.parabolicRescale 1 t₀` as a regular chart of
`H`, with the same carrier, times shifted by `-t₀` and metric `τ ↦ d.metric (τ + t₀)`. -/
def unshiftChart (d : (H.parabolicRescale 1 t₀).RegularChart)
    (hT : IsHomeomorph (shiftSpaceTime H t₀)) (hheat : ShiftChartHeat d)
    (hconj : ShiftChartConjugate d) : H.RegularChart where
  dim := d.dim
  Carrier := d.Carrier
  times := shiftChartTimes d
  ordConnected_times := by
    refine ⟨fun a ha b hb τ hτ => ?_⟩
    exact d.ordConnected_times.out ha hb ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  times_subset := shiftChartTimes_subset d
  metric τ := d.metric (τ + t₀)
  isRicciFlowOn := isRicciFlowOn_comp_add_const d.isRicciFlowOn t₀
  slice := shiftChartSlice d
  isOpenEmbedding := by
    have hfun : (fun p : d.Carrier × shiftChartTimes d =>
        (⟨⟨p.2, shiftChartTimes_subset d p.2.2⟩, shiftChartSlice d p.2 p.1⟩ : H.SpaceTime)) =
        shiftSpaceTime H t₀ ∘ d.toSpaceTime ∘
          Prod.map id (shiftChartTimesHomeomorph d) := by
      funext p
      exact spaceTime_mk_sliceCongr H (shiftChart_preTime_eq d p.2) _
    rw [hfun]
    exact (hT.homeomorph _).isOpenEmbedding.comp (d.isOpenEmbedding_toSpaceTime.comp
      (IsOpenEmbedding.id.prodMap (shiftChartTimesHomeomorph d).isOpenEmbedding))
  localIsometry t p := by
    obtain ⟨U, hU, hdist⟩ := d.localIsometry ⟨(t : ℝ) + t₀, t.2⟩ p
    refine ⟨U, hU, fun a ha b hb => ?_⟩
    have hiso := H.isometry_parabolicRescaleEquiv_one t₀ ⟨(t : ℝ) + t₀, d.times_subset t.2⟩
    rw [shiftChartSlice, shiftChartSlice, (H.sliceCongr _).edist_eq, ← hiso.edist_eq,
      MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
    exact hdist a ha b hb
  heat := hheat
  conjugate := hconj

@[simp] theorem unshiftChart_times (d : (H.parabolicRescale 1 t₀).RegularChart)
    (hT : IsHomeomorph (shiftSpaceTime H t₀)) (hheat : ShiftChartHeat d)
    (hconj : ShiftChartConjugate d) :
    (unshiftChart d hT hheat hconj).times = (· + t₀) ⁻¹' d.times := rfl

theorem mem_parabolicTimes_one {J : Set ℝ} {t₀' t' : ℝ} :
    t' ∈ parabolicTimes J 1 t₀' ↔ t' - t₀' ∈ J := by
  simp [parabolicTimes]

/-- The unshifted slice at the original time of a chart time `t'` is the rescaling inverse of
the chart slice at `t'`. -/
theorem shiftChartSlice_eq (d : (H.parabolicRescale 1 t₀).RegularChart) (t' : ℝ)
    (ht' : t' ∈ d.times) (hτ : (t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ shiftChartTimes d)
    (y : d.Carrier) :
    shiftChartSlice d ⟨_, hτ⟩ y =
      (H.parabolicRescaleEquiv 1 t₀ ⟨t', d.times_subset ht'⟩).symm (d.slice ⟨t', ht'⟩ y) := by
  have key : ∀ (a : ℝ) (ha : a ∈ d.times), a = t' →
      ∀ hpre : parabolicPreTime (⟨a, d.times_subset ha⟩ : parabolicTimes I 1 t₀) =
        ⟨(t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, shiftChartTimes_subset d hτ⟩,
      H.sliceCongr hpre ((H.parabolicRescaleEquiv 1 t₀ _).symm (d.slice ⟨a, ha⟩ y)) =
        (H.parabolicRescaleEquiv 1 t₀ ⟨t', d.times_subset ht'⟩).symm (d.slice ⟨t', ht'⟩ y) := by
    rintro a ha rfl hpre
    rfl
  exact key _ hτ (by simp) _

/-- A heat flow of `H|J` as a heat flow of the shifted restriction. -/
def shiftHeatFlow {J : Set ℝ} (hJ : J ⊆ I) (hK : parabolicTimes J 1 t₀ ⊆ parabolicTimes I 1 t₀)
    (u : (H.restrict hJ).HeatFlow) : ((H.parabolicRescale 1 t₀).restrict hK).HeatFlow where
  value t' x := u.value ⟨((t' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, t'.2⟩
    ((H.parabolicRescaleEquiv 1 t₀ ⟨t', hK t'.2⟩).symm x)
  integrable s' t' hst x := by
    have hle : (⟨((s' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, s'.2⟩ : J) ≤
        ⟨((t' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, t'.2⟩ := by
      have h0 : (s' : ℝ) ≤ t' := hst
      change ((s' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ≤ ((t' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2
      simp only [NNReal.coe_one, one_pow, div_one]
      linarith
    have h2 := H.map_symm_parabolicRescale_kernel 1 t₀ (s' := ⟨s', hK s'.2⟩)
      (t' := ⟨t', hK t'.2⟩) hst x
    have h3 := (congrArg (fun μ => Integrable
      (u.value ⟨((s' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, s'.2⟩) μ) h2).mpr (u.integrable _ _ hle _)
    exact (integrable_map_equiv _ _).1 h3
  reproduction s' t' hst x := by
    have hle : (⟨((s' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, s'.2⟩ : J) ≤
        ⟨((t' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2, t'.2⟩ := by
      have h0 : (s' : ℝ) ≤ t' := hst
      change ((s' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ≤ ((t' : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2
      simp only [NNReal.coe_one, one_pow, div_one]
      linarith
    have h2 := H.map_symm_parabolicRescale_kernel 1 t₀ (s' := ⟨s', hK s'.2⟩)
      (t' := ⟨t', hK t'.2⟩) hst x
    have h4 := integral_map_equiv (μ := (H.parabolicRescale 1 t₀).kernel _ _ hst x)
      (H.parabolicRescaleEquiv 1 t₀ ⟨s', hK s'.2⟩).symm (u.value ⟨_, s'.2⟩)
    rw [h2] at h4
    exact (u.reproduction _ _ hle _).trans h4

/-- **Condition (4) for the unshifted chart** (proof of child S2). -/
theorem shiftChartHeat (d : (H.parabolicRescale 1 t₀).RegularChart) : ShiftChartHeat d := by
  intro J hJ hJord hJleft u hu v hv c hc b hb hcb
  have hKd : parabolicTimes J 1 t₀ ⊆ d.times := by
    intro t' ht'
    have h1 : (t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 + t₀ ∈ d.times :=
      hJ (a := (t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) ht'
    simpa using h1
  have hKord : (parabolicTimes J 1 t₀).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    rw [mem_parabolicTimes_one] at hx hy ⊢
    exact hJord.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hKleft : ∀ t ∈ parabolicTimes J 1 t₀, ∃ s ∈ parabolicTimes J 1 t₀, s < t := by
    intro t ht
    rw [mem_parabolicTimes_one] at ht
    obtain ⟨s, hs, hst⟩ := hJleft _ ht
    exact ⟨s + t₀, mem_parabolicTimes_one.2 (by simpa using hs), by linarith⟩
  let u' := shiftHeatFlow (H := H) (t₀ := t₀) (hJ.trans (shiftChartTimes_subset d))
    (hKd.trans d.times_subset) u
  let v' : ℝ → d.Carrier → ℝ := fun t' y => v ((t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) y
  have hv' : ∀ (t' : ℝ) (ht' : t' ∈ parabolicTimes J 1 t₀) (y : d.Carrier),
      v' t' y = u'.value ⟨t', ht'⟩ (d.slice ⟨t', hKd ht'⟩ y) := by
    intro t' ht' y
    change v ((t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) y = _
    rw [hv _ ht' y]
    exact congrArg (u.value _)
      (shiftChartSlice_eq d t' (hKd ht') (hJ (a := (t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) ht') y)
  have hbd : ∃ C : ℝ, ∀ t y, |u'.value t y| ≤ C := by
    obtain ⟨C, hC⟩ := hu
    exact ⟨C, fun t y => hC _ _⟩
  have hc' : c + t₀ ∈ parabolicTimes J 1 t₀ := mem_parabolicTimes_one.2 (by simpa using hc)
  have hb' : b + t₀ ∈ parabolicTimes J 1 t₀ := mem_parabolicTimes_one.2 (by simpa using hb)
  have hheat := d.heat _ hKd hKord hKleft u' hbd v' hv' _ hc' _ hb' (by linarith)
  have hsh := isHeatOn_comp_add_const hcb hheat
  have hfun : (fun τ y => v' (τ + t₀) y) = v := by
    funext τ y
    simp [v']
  rwa [hfun] at hsh

/-- Relabelling the time of a conjugate heat flow inside a comap. -/
theorem comap_sliceCongr_probability {J : Set ℝ} (hJI : J ⊆ I) {X : Type*} [MeasurableSpace X]
    (μ : (H.restrict hJI).ConjugateHeatFlow) {σ τ : ℝ} (hσ : σ ∈ J) (hτ : τ ∈ J) (h : σ = τ)
    (hI : (⟨σ, hJI hσ⟩ : I) = ⟨τ, hJI hτ⟩) (f : X → H.Slice ⟨σ, hJI hσ⟩) :
    Measure.comap (fun y => H.sliceCongr hI (f y)) (μ.probability ⟨τ, hτ⟩).toMeasure =
      Measure.comap f (μ.probability ⟨σ, hσ⟩).toMeasure := by
  subst h
  rfl

/-- **Condition (5) for the unshifted chart** (proof of child S3). -/
theorem shiftChartConjugate (d : (H.parabolicRescale 1 t₀).RegularChart) :
    ShiftChartConjugate d := by
  intro J hJ hJord hJright μ
  have hKd : parabolicTimes J 1 t₀ ⊆ d.times := by
    intro t' ht'
    have h1 : (t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 + t₀ ∈ d.times :=
      hJ (a := (t' - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) ht'
    simpa using h1
  have hKord : (parabolicTimes J 1 t₀).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    rw [mem_parabolicTimes_one] at hx hy ⊢
    exact hJord.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hKright : ∀ s ∈ parabolicTimes J 1 t₀, ∃ t ∈ parabolicTimes J 1 t₀, s < t := by
    intro s hs
    rw [mem_parabolicTimes_one] at hs
    obtain ⟨t, ht, hst⟩ := hJright _ hs
    exact ⟨t + t₀, mem_parabolicTimes_one.2 (by simpa using ht), by linarith⟩
  have hmem : ∀ τ ∈ J, τ + t₀ ∈ parabolicTimes J 1 t₀ :=
    fun τ hτ => mem_parabolicTimes_one.2 (by simpa using hτ)
  let hJH := hJ.trans (shiftChartTimes_subset d)
  let μ' : ((H.parabolicRescale 1 t₀).restrict (hKd.trans d.times_subset)).ConjugateHeatFlow :=
    μ.parabolicRescale (H.restrict hJH) 1 t₀
  obtain ⟨v', hv0, hvm, hvpde⟩ := d.conjugate _ hKd hKord hKright μ'
  refine ⟨fun τ y => v' (τ + t₀) y, fun τ hτ y => hv0 _ (hmem τ hτ) y, ?_, ?_⟩
  · intro τ hτ
    rw [← hvm (τ + t₀) (hmem τ hτ)]
    have hτd : τ + t₀ ∈ d.times := hKd (hmem τ hτ)
    set E := H.parabolicRescaleEquiv 1 t₀ ⟨τ + t₀, d.times_subset hτd⟩
    have hA := comap_sliceCongr_probability hJH μ (σ := (τ + t₀ - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2)
      (hmem τ hτ) hτ (by simp) (shiftChart_preTime_eq d ⟨τ, hJ hτ⟩)
      (fun y => E.symm (d.slice ⟨τ + t₀, hτd⟩ y))
    refine hA.trans ?_
    have hf' : ∀ s, MeasurableSet s → MeasurableSet (d.slice ⟨τ + t₀, hτd⟩ '' s) :=
      fun s hs => (d.measurableEmbedding_slice_of_sigmaCompact hτd).measurableSet_image.mpr hs
    have hc := Measure.comap_comap (f := d.slice ⟨τ + t₀, hτd⟩) (g := E.symm) hf'
      E.symm.injective (fun s hs => E.symm.measurableSet_image.mpr hs)
      (μ.probability ⟨_, hmem τ hτ⟩).toMeasure
    exact hc.symm.trans (congrArg (Measure.comap _) (MeasurableEquiv.comap_symm E))
  · intro a ha b hb hab
    exact isConjugateHeatOn_comp_add_const
      (hvpde (a + t₀) (hmem a ha) (b + t₀) (hmem b hb) (by linarith))

end Shift

/-! ## The natural topology of the time shift (proof of child S1) -/

section ShiftTopology

open MeasureTheory.ProbabilityMeasure

variable {I : Set ℝ} {H : MetricFlow.{u} I} {t₀ : ℝ}

theorem coe_parabolicPreTime_one (t' : parabolicTimes I 1 t₀) :
    (parabolicPreTime t' : ℝ) = t' - t₀ := by
  simp

/-- The inverse of the shift: `(t, x) ↦ (t + t₀, x)`. -/
def unshiftSpaceTime (H : MetricFlow.{u} I) (t₀ : ℝ) :
    H.SpaceTime → (H.parabolicRescale 1 t₀).SpaceTime :=
  fun y => ⟨parabolicPostTime (c := 1) (t₀ := t₀) y.time, H.parabolicRescaleEquiv 1 t₀ _
    (H.sliceCongr (parabolicPreTime_postTime (c := 1) (t₀ := t₀) y.time).symm y.point)⟩

theorem unshift_shiftSpaceTime (x : (H.parabolicRescale 1 t₀).SpaceTime) :
    unshiftSpaceTime H t₀ (shiftSpaceTime H t₀ x) = x := by
  obtain ⟨a, p⟩ := x
  have key : ∀ (b : parabolicTimes I 1 t₀) (hab : b = a)
      (h : parabolicPreTime a = parabolicPreTime b),
      (⟨b, H.parabolicRescaleEquiv 1 t₀ b
        (H.sliceCongr h ((H.parabolicRescaleEquiv 1 t₀ a).symm p))⟩ :
          (H.parabolicRescale 1 t₀).SpaceTime) = ⟨a, p⟩ := by
    rintro b rfl h
    change (⟨b, H.parabolicRescaleEquiv 1 t₀ b ((H.parabolicRescaleEquiv 1 t₀ b).symm p)⟩ :
      (H.parabolicRescale 1 t₀).SpaceTime) = _
    rw [MeasurableEquiv.apply_symm_apply]
  exact key _ (parabolicPostTime_preTime a) _

theorem shift_unshiftSpaceTime (y : H.SpaceTime) :
    shiftSpaceTime H t₀ (unshiftSpaceTime H t₀ y) = y := by
  obtain ⟨t, p⟩ := y
  simp only [shiftSpaceTime, unshiftSpaceTime]
  exact spaceTime_mk_sliceCongr H _ p

/-- Kernel measures of the shifted flow are the original ones, transported by an isometry. -/
theorem shift_kernelProbability {base' c' : parabolicTimes I 1 t₀} {base : I}
    (hB : base = parabolicPreTime base') (h : base' ≤ c') (h₂ : base ≤ parabolicPreTime c')
    (w : (H.parabolicRescale 1 t₀).Slice c') :
    (H.parabolicRescale 1 t₀).kernelProbability base' c' h w =
      (H.kernelProbability base (parabolicPreTime c') h₂
        ((H.parabolicRescaleEquiv 1 t₀ c').symm w)).map
        (H.parabolicRescaleEquiv 1 t₀ base' ∘ H.sliceCongr hB) := by
  subst hB
  obtain ⟨w, rfl⟩ := (H.parabolicRescaleEquiv 1 t₀ c').surjective w
  apply Subtype.ext
  change (H.parabolicRescale 1 t₀).kernel base' c' h (H.parabolicRescaleEquiv 1 t₀ c' w) =
    (H.kernel _ _ h₂ ((H.parabolicRescaleEquiv 1 t₀ c').symm
      (H.parabolicRescaleEquiv 1 t₀ c' w))).map
      (H.parabolicRescaleEquiv 1 t₀ base' ∘ H.sliceCongr rfl)
  rw [parabolicRescale_kernel_apply, MeasurableEquiv.symm_apply_apply]
  rfl

/-- **Parabolic balls correspond under the shift.** -/
theorem shift_mem_parabolicBall_iff (x z : (H.parabolicRescale 1 t₀).SpaceTime) (r : ℝ≥0)
    (hb' : (x.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ parabolicTimes I 1 t₀)
    (hb : ((shiftSpaceTime H t₀ x).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ I) :
    shiftSpaceTime H t₀ z ∈ H.parabolicBall (shiftSpaceTime H t₀ x) r hb ↔
      z ∈ (H.parabolicRescale 1 t₀).parabolicBall x r hb' := by
  obtain ⟨a, p⟩ := x
  obtain ⟨b, q⟩ := z
  have hB : (⟨(parabolicPreTime a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb⟩ : I) =
      parabolicPreTime (⟨(a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb'⟩ : parabolicTimes I 1 t₀) := by
    apply Subtype.ext
    simp only [coe_parabolicPreTime_one]
    ring
  have hψ : Isometry (H.parabolicRescaleEquiv 1 t₀ ⟨(a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb'⟩ ∘
      H.sliceCongr hB) :=
    (H.isometry_parabolicRescaleEquiv_one t₀ _).comp (H.sliceCongr hB).isometry
  have hW : ∀ (c' : parabolicTimes I 1 t₀) (w : (H.parabolicRescale 1 t₀).Slice c')
      (h₁ : (⟨(a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb'⟩ : parabolicTimes I 1 t₀) ≤ c')
      (h₂ : (⟨(parabolicPreTime a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb⟩ : I) ≤ parabolicPreTime c')
      (c'' : parabolicTimes I 1 t₀) (w' : (H.parabolicRescale 1 t₀).Slice c'')
      (h₁' : (⟨(a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb'⟩ : parabolicTimes I 1 t₀) ≤ c'')
      (h₂' : (⟨(parabolicPreTime a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb⟩ : I) ≤ parabolicPreTime c''),
      wassersteinOnePrimal ((H.parabolicRescale 1 t₀).kernelProbability _ c' h₁ w)
        ((H.parabolicRescale 1 t₀).kernelProbability _ c'' h₁' w') =
      wassersteinOnePrimal (H.kernelProbability _ _ h₂ ((H.parabolicRescaleEquiv 1 t₀ c').symm w))
        (H.kernelProbability _ _ h₂' ((H.parabolicRescaleEquiv 1 t₀ c'').symm w')) := by
    intro c' w h₁ h₂ c'' w' h₁' h₂'
    rw [shift_kernelProbability hB h₁ h₂, shift_kernelProbability hB h₁' h₂',
      wassersteinOnePrimal_map_eq _ _ hψ]
  have ha := coe_parabolicPreTime_one a
  have hb₀ := coe_parabolicPreTime_one b
  constructor
  · rintro ⟨hy, h1, h2⟩
    have hy0 : (parabolicPreTime a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ parabolicPreTime b := hy
    have h10 : (parabolicPreTime b : ℝ) ≤ parabolicPreTime a + ((r ^ 2 : ℝ≥0) : ℝ) := h1
    have hy' : (⟨(a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb'⟩ : parabolicTimes I 1 t₀) ≤ b := by
      change (a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ b
      linarith
    refine ⟨hy', show (b : ℝ) ≤ a + ((r ^ 2 : ℝ≥0) : ℝ) by linarith, ?_⟩
    exact (hW a p (sub_le_self _ (r ^ 2).coe_nonneg) (sub_le_self _ (r ^ 2).coe_nonneg)
      b q hy' hy).trans_lt h2
  · rintro ⟨hy, h1, h2⟩
    have hy0 : (a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ b := hy
    have h10 : (b : ℝ) ≤ a + ((r ^ 2 : ℝ≥0) : ℝ) := h1
    have hy' : (⟨(parabolicPreTime a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb⟩ : I) ≤
        parabolicPreTime b := by
      change (parabolicPreTime a : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ parabolicPreTime b
      linarith
    refine ⟨hy', show (parabolicPreTime b : ℝ) ≤ parabolicPreTime a + ((r ^ 2 : ℝ≥0) : ℝ) by
      linarith, ?_⟩
    exact (hW a p (sub_le_self _ (r ^ 2).coe_nonneg) (sub_le_self _ (r ^ 2).coe_nonneg)
      b q hy hy').symm.trans_lt h2

theorem shift_base_mem_iff (x : (H.parabolicRescale 1 t₀).SpaceTime) (ρ : ℝ) :
    ((shiftSpaceTime H t₀ x).time : ℝ) - ρ ∈ I ↔ (x.time : ℝ) - ρ ∈ parabolicTimes I 1 t₀ := by
  have h : ((shiftSpaceTime H t₀ x).time : ℝ) = x.time - t₀ := coe_parabolicPreTime_one x.time
  rw [h, mem_parabolicTimes_one]
  constructor <;> intro hm <;> convert hm using 1 <;> ring

/-- **Child S1, proved: the time shift is a homeomorphism of spacetimes.** -/
theorem isHomeomorph_shiftSpaceTime (H : MetricFlow.{u} I) (t₀ : ℝ) :
    IsHomeomorph (shiftSpaceTime H t₀) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [continuous_def]
    intro U hU x hx
    obtain ⟨r, hr, hUr⟩ := (H.isOpen_natural_iff U).mp hU (shiftSpaceTime H t₀ x) hx
    refine ⟨r, hr, fun r' hr' hle hb' z hz => ?_⟩
    have hb := (shift_base_mem_iff x _).2 hb'
    exact hUr r' hr' hle hb ((shift_mem_parabolicBall_iff x z r' hb' hb).2 hz)
  · intro U hU y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨r, hr, hUr⟩ := ((H.parabolicRescale 1 t₀).isOpen_natural_iff U).mp hU x hx
    refine ⟨r, hr, fun r' hr' hle hb w hw => ?_⟩
    have hb' := (shift_base_mem_iff x _).1 hb
    rw [← shift_unshiftSpaceTime (H := H) (t₀ := t₀) w] at hw ⊢
    exact ⟨_, hUr r' hr' hle hb' ((shift_mem_parabolicBall_iff x _ r' hb' hb).1 hw), rfl⟩
  · rw [Function.bijective_iff_has_inverse]
    exact ⟨unshiftSpaceTime H t₀, unshift_shiftSpaceTime, shift_unshiftSpaceTime⟩

end ShiftTopology

/-! ## The children -/

/-- **Child S1: the time shift is a homeomorphism of spacetimes** (Bamler II Definition 3.32,
natural topology; Lemma 3.4 with factor `1`). For every metric flow `H` and `t₀`, the map
`shiftSpaceTime H t₀ : (H.parabolicRescale 1 t₀).SpaceTime → H.SpaceTime`, `(t', x) ↦ (t' - t₀, x)`,
is a homeomorphism for the natural topologies.

*Why true (route).* It is a bijection (inverse `(t, x) ↦ (t + t₀, x)`). With factor `1` the slice
identifications are isometries (`isometry_parabolicRescaleEquiv_one`) and the kernels correspond
(`parabolicRescale_kernel_apply`), so `W₁` distances of kernel measures and hence the P-star
neighbourhoods `P*(x; A, T⁻, T⁺)` correspond exactly, with base times shifted by `t₀`. The proof
of `FlowIsometry.spaceTimeHomeomorph` (`isOpen_natural_iff`, small-ball rule) then applies in
both directions, the only change being the time relabelling `MetricFlow.sliceCongr`.
Size: 120–180 lines.

*Refute verdict (adversarial).* Not vacuous (any nonempty flow). No hypothesis on `H` or on the
time set `I` is needed: the shift is an isomorphism of all the structure (times, slices,
distances, kernels), and the natural topology is defined from these alone; left-isolated times
shift to left-isolated times. Junk: `parabolicPreTime` with `c = 1` is `t' - t₀` up to the
division by `1 ^ 2`. -/
def ShiftSpaceTimeHomeomorphStatement : Prop :=
  ∀ (I : Set ℝ) (H : MetricFlow.{u} I) (t₀ : ℝ), IsHomeomorph (shiftSpaceTime H t₀)

/-- **Child S2: condition (4) of Definition 9.11 survives the time shift.** For every regular
chart `d` of `H.parabolicRescale 1 t₀`, the unshifted data (times `τ` with `τ + t₀ ∈ d.times`,
slices through `parabolicRescaleEquiv` and `sliceCongr`, metric `τ ↦ d.metric (τ + t₀)`)
satisfy the heat condition.

*Why true (route).* Given `J`, a bounded heat flow `u` of `H|J` and `v` its pullback, put
`J' = J + t₀ ⊆ d.times` (ordered, left-accumulating) and transport `u` to a heat flow `u'` of
`(H.parabolicRescale 1 t₀)|J'` (`u'(t', x) = u(t' - t₀, x)`; integrability and reproduction
through `parabolicRescale_kernel_apply`, `map_sliceCongr_kernel`, `integral_map_equiv`). Then
`d.heat` gives `IsHeatOn [c + t₀, b + t₀]` for `t' ↦ v (t' - t₀)` and `d.metric`; shifting back
(`HasDerivAt.comp_add_const`, smooth composition with `(t, y) ↦ (t + t₀, y)`, and
`leviCivitaFamily` of the shifted family at `t` is that of `d.metric` at `t + t₀`) gives the
claim. Size: 150–200 lines.

*Refute verdict (adversarial).* Not vacuous (static flat charts). The bound on `u` and the
left-accumulation of `J` are transported unchanged. The relation `v t y = u(...)` is only used on
`J`, so values of `v` outside `J` are junk on both sides. -/
def ShiftChartHeatStatement : Prop :=
  ∀ (I : Set ℝ) (H : MetricFlow.{u} I) (t₀ : ℝ) (d : (H.parabolicRescale 1 t₀).RegularChart),
    ShiftChartHeat d

/-- **Child S3: condition (5) of Definition 9.11 survives the time shift.** For every regular
chart `d` of `H.parabolicRescale 1 t₀`, the unshifted data satisfy the conjugate heat condition.

*Why true (route).* Given `J` and a conjugate heat flow `μ` of `H|J`, transport it to a conjugate
heat flow `μ'` of `(H.parabolicRescale 1 t₀)|(J + t₀)` (`μ'_{t'} = (μ_{t' - t₀})` pushed by
`sliceCongr` and `parabolicRescaleEquiv`; reproduction as in
`ConjugateHeatFlow.parabolicRescale`). `d.conjugate` gives a density `v'`; put
`v τ = v' (τ + t₀)`. The measure identity is `Measure.comap` of the same pushforward, and
`IsConjugateHeatOn` shifts back as in S2, with `deriv_comp_add_const` for the trace term
`traceTimeDerivMetric`. Size: 180–250 lines.

*Refute verdict (adversarial).* Not vacuous. Nonnegativity and the density identity are pointwise
in `t ∈ J` and carry over verbatim; the comap is along the same slice map up to the measurable
equivalences, which preserve the probability measures. -/
def ShiftChartConjugateStatement : Prop :=
  ∀ (I : Set ℝ) (H : MetricFlow.{u} I) (t₀ : ℝ) (d : (H.parabolicRescale 1 t₀).RegularChart),
    ShiftChartConjugate d

/-- **Child S1, proved.** -/
theorem shiftSpaceTimeHomeomorphStatement : ShiftSpaceTimeHomeomorphStatement.{u} :=
  fun _ H t₀ => isHomeomorph_shiftSpaceTime H t₀

/-- **Child S2, proved.** -/
theorem shiftChartHeatStatement : ShiftChartHeatStatement.{u} :=
  fun _ _ _ d => shiftChartHeat d

/-- **Child S3, proved.** -/
theorem shiftChartConjugateStatement : ShiftChartConjugateStatement.{u} :=
  fun _ _ _ d => shiftChartConjugate d

/-! ## The assembly -/

/-- **`CentredRegularRicciTransportStatement` over the three shift children.** -/
theorem centredRegularRicciTransport_of_children
    (hT : ShiftSpaceTimeHomeomorphStatement.{u}) (hheat : ShiftChartHeatStatement.{u})
    (hconj : ShiftChartConjugateStatement.{u}) :
    CentredRegularRicciTransportStatement.{u} := by
  intro R R' hR hR' Ψ hRic c s hs q hs2 hreg
  -- `s` is an interior chart time.
  have hIs : R.times ∈ 𝓝 s := by
    rw [hR]
    exact Iic_mem_nhds (by linarith)
  have hint : s ∈ interior c.times := mem_interior_times_of_regularPart c hs q hIs hreg
  -- Step 1: restrict to the window `t < -1/2`.
  have hJI : baseChangeTimes ⊆ R.times := baseChangeTimes_subset.trans hR.symm.subset
  have hJord : (baseChangeTimes : Set ℝ).OrdConnected := by
    rw [baseChangeTimes_eq]
    exact ordConnected_Iio
  have hJopen : IsOpen (Subtype.val ⁻¹' baseChangeTimes : Set R.times) := by
    rw [baseChangeTimes_eq]
    exact isOpen_Iio.preimage continuous_subtype_val
  have hmem : ∀ x : ℝ, x ∈ (baseChangeTimes : Set ℝ) ↔ x < -1 / 2 := fun x => by
    rw [baseChangeTimes_eq]
    rfl
  have hJleft : ∀ t : (baseChangeTimes : Set ℝ),
      IsLeftAccumulationTime baseChangeTimes t := by
    intro t ε hε
    have ht : (t : ℝ) < -1 / 2 := (hmem t).1 t.2
    exact ⟨(t : ℝ) - ε / 2, (hmem _).2 (by linarith), by linarith, by linarith⟩
  let c₁ := c.restrictFlowTime hJI hJord hJopen hJleft
  -- Step 2: through the base-change isometry.
  let c₂ := c₁.mapFlowIsometry Ψ
  -- Step 3: undo the time shift.
  let H := R'.flow.restrict ((Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0).trans hR'.symm.subset)
  let c₃ : H.RegularChart := unshiftChart (H := H) (t₀ := -1 / 2) c₂ (hT _ H _)
    (hheat _ H _ c₂) (hconj _ H _ c₂)
  -- Step 4: lift to `R'`.
  have hopen' : IsOpen (Subtype.val ⁻¹' Iio (0 : ℝ) : Set R'.times) :=
    isOpen_Iio.preimage continuous_subtype_val
  have hleft' : ∀ t : Iio (0 : ℝ), IsLeftAccumulationTime (Iio 0) t := by
    intro t ε hε
    have ht : (t : ℝ) < 0 := t.2
    exact ⟨(t : ℝ) - ε / 2, show (t : ℝ) - ε / 2 < 0 by linarith, by linarith, by linarith⟩
  let c₄ : R'.flow.RegularChart := c₃.liftTimeRestrictionOfLeftAccumulation hopen' hleft'
  -- The point `(q, s + 1/2)` of `c₄`.
  have hsJ : s ∈ (baseChangeTimes : Set ℝ) := (hmem s).2 hs2
  have hss : s + 1 / 2 + -1 / 2 = s := by ring
  have hs' : s + 1 / 2 ∈ c₄.times := by
    change s + 1 / 2 + -1 / 2 ∈ c.times ∩ baseChangeTimes
    rw [hss]
    exact ⟨hs, hsJ⟩
  have hint' : s + 1 / 2 ∈ interior c₄.times := by
    rw [mem_interior_iff_mem_nhds]
    change (· + -1 / 2) ⁻¹' (c.times ∩ baseChangeTimes) ∈ 𝓝 (s + 1 / 2)
    have hn : c.times ∩ baseChangeTimes ∈ 𝓝 (s + 1 / 2 + -1 / 2) := by
      rw [hss]
      refine inter_mem (mem_interior_iff_mem_nhds.mp hint) ?_
      rw [baseChangeTimes_eq]
      exact Iio_mem_nhds hs2
    exact (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hn
  have hreg' := regularChart_toSpaceTime_mem_regularPart_of_interior c₄ q hint' hs'
  have h0 := hRic c₄ (s + 1 / 2) hs' q (by linarith) hreg'
  change metricRicciAt (c.metric (s + 1 / 2 + -1 / 2)) q = 0 at h0
  rwa [hss] at h0

/-- **K2 (`CentredRegularRicciTransportStatement`), proved.** -/
theorem centredRegularRicciTransport : CentredRegularRicciTransportStatement.{u} :=
  centredRegularRicciTransport_of_children shiftSpaceTimeHomeomorphStatement
    shiftChartHeatStatement shiftChartConjugateStatement

end RicciFlow.Bamler.Structure
