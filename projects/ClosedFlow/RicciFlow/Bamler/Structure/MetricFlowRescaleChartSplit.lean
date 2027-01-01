/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.MetricFlowRescaleStarProof
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # (b2-i) `MetricFlowRescaleChartStatement`, split by chart field (J353)

Bamler II, arXiv:2008.09298v2, Lemma 3.4 (parabolic rescaling) and Definition 9.11 (regular
charts); used in Bamler III, arXiv:2009.03243v2, the reduction to `T_∞ > 1` (l.4471–4480).

A regular chart `d` of `F^{λ, 0}` with metrics `g'_{t'}` gives the chart `rescaleChart d` of `F`:
the same manifold, times `λ⁻² I'_d = (λ² ·)⁻¹' I'_d`, slices
`t ↦ (parabolicRescaleEquiv λ 0 _).symm ∘ d.slice (λ² t)` and metrics
`g_t = λ⁻² g'_{λ² t}` (`rescaleChartMetric`). Fields:

* (c1) open embedding: proved here, from `isHomeomorph_parabolicPreSpaceTime` (J342) and the
  time homeomorphism `t ↦ λ² t`;
* local isometry: proved here, `d_{λ⁻² g'} = λ⁻¹ d_{g'}` (`edistOf_scale`) and the slice
  distances of `F` are `λ⁻¹` those of `F^{λ, 0}` (`edist_parabolicRescaleEquiv`);
* (c2) Ricci flow: `RicciFlowParabolicRescaleStatement` (generic geometry), proved by
  `ricciFlowParabolicRescale` (`ricciTensor_scaleMetric`, `LocallySmoothOn.scale_reparametrize`);
* (c3) heat field (4): child `MetricFlowRescaleChartHeatStatement`;
* (c4) conjugate field (5): child `MetricFlowRescaleChartConjugateStatement`.

`metricFlowRescaleChart_of_children` proves (b2-i) over (c2)–(c4), and
`noncollapsedSpacetimeStarCoverFinite_of_rescaleChartFields` gives (F) over Assumption 15.6 at
`Δ = 4`, (W), (R1) and the two open children (c3), (c4).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, `Lem_tdrrm`(g), SC / FX inputs or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

open NoncollapsedStarCoverRescaleAux

attribute [local instance] borelOf

/-- **Child (c2) of (b2-i): a smooth Ricci flow under parabolic rescaling.** If `(g_t)_{t ∈ J}` is
a smooth Ricci flow, then so is `(c⁻¹ g_{c t})_{t ∈ c⁻¹ J}` for `c > 0`.
In TeX: $\partial_t (c^{-1} g_{ct}) = (\partial_{t'} g)_{ct} = -2\,\mathrm{Ric}(g_{ct})
= -2\,\mathrm{Ric}(c^{-1} g_{ct})$.
*Why true:* the Ricci tensor is scale invariant, the time derivative of `t ↦ g_{c t}` within
`(c ·)⁻¹' J` is `c` times that of `g` within `J` (chain rule along the affine map
`t ↦ c t`, which maps `(c ·)⁻¹' J` into `J`), and local smooth extendibility is preserved by the
smooth map `(t, y) ↦ (c t, y)` and the constant factor `c⁻¹`.
*Size:* 80–150 lines (scale invariance of `ricciTensor` may need a short port of
`metricScalarAt_scaleMetric`'s proof). -/
def RicciFlowParabolicRescaleStatement : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (J : Set ℝ)
    (c : ℝ) (hc : 0 < c),
    RicciFlow.Geometry.IsRicciFlowOn g J →
      RicciFlow.Geometry.IsRicciFlowOn (fun t => scaleMetric c⁻¹ (inv_pos.mpr hc) (g (c * t)))
        ((fun t => c * t) ⁻¹' J)

/-- **Child (c2) proved**: a smooth Ricci flow under parabolic rescaling. -/
theorem ricciFlowParabolicRescale : RicciFlowParabolicRescaleStatement := by
  intro n M _ _ _ _ g J c hc h
  refine ⟨fun a ha b hb hab => ?_, fun t ht x v w => ?_⟩
  · have h1 : MetricFamilyLocallySmoothOn g (c * a) (c * b) :=
      h.locallySmooth (c * a) ha (c * b) hb (mul_le_mul_of_nonneg_left hab hc.le)
    exact RicciFlow.Geometry.Metric.Family.LocallySmoothOn.scale_reparametrize
      (J := Icc (c * a) (c * b)) (J' := Icc a b) h1 (inv_pos.mpr hc)
      (contDiff_const.mul contDiff_id) fun r hr =>
        ⟨mul_le_mul_of_nonneg_left hr.1 hc.le, mul_le_mul_of_nonneg_left hr.2 hc.le⟩
  · have h1 := (h.equation (c * t) ht x v w).scomp t
      ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt (mapsTo_preimage (fun r => c * r) J)
    have h2 := h1.const_mul c⁻¹
    rw [ricciTensor_scaleMetric]
    convert h2 using 1
    · funext r
      simp
    · rw [smul_eq_mul, mul_one, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

namespace MetricFlowRescaleChartAux

variable {I : Set ℝ} {F : MetricFlow.{0} I} {lam : ℝ≥0} [NeZero lam]

theorem sq_mul_div_sq (lam : ℝ≥0) [NeZero lam] (τ : ℝ) :
    ((lam : ℝ) ^ 2 * τ - 0) / (lam : ℝ) ^ 2 = τ := by
  rw [sub_zero, mul_div_cancel_left₀ _ (sq_scale_pos (c := lam)).ne']

/-- Relabelling the time of a spacetime point along an equality of times. -/
theorem spaceTime_mk_sliceCongr_eq (H : MetricFlow.{0} I) {s t : I} (h : s = t)
    (x : H.Slice s) : (⟨t, H.sliceCongr h x⟩ : H.SpaceTime) = ⟨s, x⟩ := by
  subst h
  rfl

/-- The times `λ⁻² I'_d` of the scaled chart. -/
def rescaleChartTimes (d : (F.parabolicRescale lam 0).RegularChart) : Set ℝ :=
  (fun t : ℝ => (lam : ℝ) ^ 2 * t) ⁻¹' d.times

theorem rescaleChartTimes_subset (d : (F.parabolicRescale lam 0).RegularChart) :
    rescaleChartTimes d ⊆ I := by
  intro τ hτ
  have h : ((lam : ℝ) ^ 2 * τ - 0) / (lam : ℝ) ^ 2 ∈ I := d.times_subset hτ
  rwa [sq_mul_div_sq] at h

theorem rescaleChart_preTime_eq (d : (F.parabolicRescale lam 0).RegularChart)
    (τ : rescaleChartTimes d) :
    parabolicPreTime (⟨(lam : ℝ) ^ 2 * τ, d.times_subset τ.2⟩ : parabolicTimes I lam 0) =
      ⟨τ, rescaleChartTimes_subset d τ.2⟩ :=
  Subtype.ext (sq_mul_div_sq lam τ)

/-- The slice maps of the scaled chart: `t ↦ (parabolicRescaleEquiv λ 0 _).symm ∘ d.slice (λ² t)`.
-/
def rescaleChartSlice (d : (F.parabolicRescale lam 0).RegularChart) (τ : rescaleChartTimes d)
    (y : d.Carrier) : F.Slice ⟨τ, rescaleChartTimes_subset d τ.2⟩ :=
  F.sliceCongr (rescaleChart_preTime_eq d τ)
    ((F.parabolicRescaleEquiv lam 0 _).symm (d.slice ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩ y))

/-- The metrics `g_t = λ⁻² g'_{λ² t}` of the scaled chart. -/
def rescaleChartMetric (d : (F.parabolicRescale lam 0).RegularChart) (τ : ℝ) :
    SmoothRiemannianMetric (𝓡 d.dim) d.Carrier :=
  scaleMetric ((lam : ℝ) ^ 2)⁻¹ (inv_pos.mpr (sq_scale_pos (c := lam)))
    (d.metric ((lam : ℝ) ^ 2 * τ))

/-- The time scaling `τ ↦ λ² τ` between the chart times. -/
def rescaleChartTimesHomeomorph (d : (F.parabolicRescale lam 0).RegularChart) :
    rescaleChartTimes d ≃ₜ d.times where
  toFun τ := ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩
  invFun τ' := ⟨(τ' : ℝ) / (lam : ℝ) ^ 2,
    show (lam : ℝ) ^ 2 * ((τ' : ℝ) / (lam : ℝ) ^ 2) ∈ d.times by
      rw [mul_div_cancel₀ _ (sq_scale_pos (c := lam)).ne']
      exact τ'.2⟩
  left_inv τ := Subtype.ext (mul_div_cancel_left₀ _ (sq_scale_pos (c := lam)).ne')
  right_inv τ' := Subtype.ext (mul_div_cancel₀ _ (sq_scale_pos (c := lam)).ne')
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const _).subtype_mk _

/-- Condition (4) of Definition 9.11 for the scaled chart data. -/
def RescaleChartHeat (d : (F.parabolicRescale lam 0).RegularChart) : Prop :=
  ∀ (J : Set ℝ) (hJ : J ⊆ rescaleChartTimes d), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
    ∀ u : (F.restrict (hJ.trans (rescaleChartTimes_subset d))).HeatFlow,
      (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
    ∀ v : ℝ → d.Carrier → ℝ,
      (∀ (t : ℝ) (ht : t ∈ J) (y : d.Carrier),
        v t y = u.value ⟨t, ht⟩ (rescaleChartSlice d ⟨t, hJ ht⟩ y)) →
      ∀ c ∈ J, ∀ b ∈ J, ∀ hcb : c ≤ b,
        IsHeatOn (RealTimeInterval.closed c b hcb) (leviCivitaFamily (rescaleChartMetric d)) v

/-- Condition (5) of Definition 9.11 for the scaled chart data. -/
def RescaleChartConjugate (d : (F.parabolicRescale lam 0).RegularChart) : Prop :=
  ∀ (J : Set ℝ) (hJ : J ⊆ rescaleChartTimes d), J.OrdConnected → (∀ s ∈ J, ∃ t ∈ J, s < t) →
    ∀ μ : (F.restrict (hJ.trans (rescaleChartTimes_subset d))).ConjugateHeatFlow,
    ∃ v : ℝ → d.Carrier → ℝ, (∀ t ∈ J, ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ J),
        Measure.comap (rescaleChartSlice d ⟨t, hJ ht⟩) (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 d.dim) d.Carrier (rescaleChartMetric d t)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c ∈ J, ∀ b ∈ J, c ≤ b → IsConjugateHeatOn (rescaleChartMetric d) c b v

/-- Local isometry of the scaled slices: `d_F = λ⁻¹ d_{F^{λ,0}}` and `d_{λ⁻² g'} = λ⁻¹ d_{g'}`. -/
theorem edist_rescaleChartSlice (d : (F.parabolicRescale lam 0).RegularChart)
    (τ : rescaleChartTimes d) (a b : d.Carrier)
    (h : edist (d.slice ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩ a) (d.slice ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩ b) =
      riemannianEDistOf (I := 𝓡 d.dim) (d.metric ((lam : ℝ) ^ 2 * τ)) a b) :
    edist (rescaleChartSlice d τ a) (rescaleChartSlice d τ b) =
      riemannianEDistOf (I := 𝓡 d.dim) (rescaleChartMetric d τ) a b := by
  set E := F.parabolicRescaleEquiv lam 0 ⟨(lam : ℝ) ^ 2 * τ, d.times_subset τ.2⟩
  have hE : edist (d.slice ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩ a) (d.slice ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩ b) =
      (lam : ℝ≥0∞) * edist (E.symm (d.slice ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩ a))
        (E.symm (d.slice ⟨(lam : ℝ) ^ 2 * τ, τ.2⟩ b)) := by
    rw [← edist_parabolicRescaleEquiv, MeasurableEquiv.apply_symm_apply,
      MeasurableEquiv.apply_symm_apply]
  have hlam0 : (lam : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NeZero.ne lam)
  have hsq : ENNReal.ofReal (Real.sqrt ((lam : ℝ) ^ 2)⁻¹) = (lam : ℝ≥0∞)⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq (NNReal.coe_nonneg _),
      ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne lam))),
      ENNReal.ofReal_coe_nnreal]
  rw [rescaleChartSlice, rescaleChartSlice, (F.sliceCongr _).edist_eq, rescaleChartMetric,
    edistOf_scale, ← h, hE, hsq, ← mul_assoc, ENNReal.inv_mul_cancel hlam0 ENNReal.coe_ne_top,
    one_mul]

/-- **The scaled chart** of a regular chart `d` of `F^{λ, 0}`: a regular chart of `F` with the
same carrier, times `λ⁻² I'_d` and metrics `λ⁻² g'_{λ² t}`, over the fields (c2)–(c4). -/
def rescaleChart (d : (F.parabolicRescale lam 0).RegularChart)
    (hRF : RicciFlow.Geometry.IsRicciFlowOn (rescaleChartMetric d) (rescaleChartTimes d))
    (hheat : RescaleChartHeat d) (hconj : RescaleChartConjugate d) : F.RegularChart where
  dim := d.dim
  Carrier := d.Carrier
  times := rescaleChartTimes d
  ordConnected_times := by
    have hl := (sq_scale_pos (c := lam)).le
    refine ⟨fun a ha b hb τ hτ => ?_⟩
    exact d.ordConnected_times.out ha hb
      ⟨mul_le_mul_of_nonneg_left hτ.1 hl, mul_le_mul_of_nonneg_left hτ.2 hl⟩
  times_subset := rescaleChartTimes_subset d
  metric := rescaleChartMetric d
  isRicciFlowOn := hRF
  slice := rescaleChartSlice d
  isOpenEmbedding := by
    have hfun : (fun p : d.Carrier × rescaleChartTimes d =>
        (⟨⟨p.2, rescaleChartTimes_subset d p.2.2⟩, rescaleChartSlice d p.2 p.1⟩ : F.SpaceTime)) =
        parabolicPreSpaceTime F lam 0 ∘ d.toSpaceTime ∘
          Prod.map id (rescaleChartTimesHomeomorph d) := by
      funext p
      exact spaceTime_mk_sliceCongr_eq F (rescaleChart_preTime_eq d p.2) _
    rw [hfun]
    exact ((isHomeomorph_parabolicPreSpaceTime F lam).homeomorph _).isOpenEmbedding.comp
      (d.isOpenEmbedding_toSpaceTime.comp
        (IsOpenEmbedding.id.prodMap (rescaleChartTimesHomeomorph d).isOpenEmbedding))
  localIsometry t p := by
    obtain ⟨U, hU, hdist⟩ := d.localIsometry ⟨(lam : ℝ) ^ 2 * t, t.2⟩ p
    exact ⟨U, hU, fun a ha b hb => edist_rescaleChartSlice d t a b (hdist a ha b hb)⟩
  heat := hheat
  conjugate := hconj

@[simp] theorem rescaleChart_times (d : (F.parabolicRescale lam 0).RegularChart)
    (hRF : RicciFlow.Geometry.IsRicciFlowOn (rescaleChartMetric d) (rescaleChartTimes d))
    (hheat : RescaleChartHeat d) (hconj : RescaleChartConjugate d) :
    (rescaleChart d hRF hheat hconj).times = (fun t : ℝ => (lam : ℝ) ^ 2 * t) ⁻¹' d.times :=
  rfl

/-- The original point of every point of `d` lies in the image of the scaled chart. -/
theorem parabolicPreSpaceTime_mem_range_rescaleChart
    (d : (F.parabolicRescale lam 0).RegularChart)
    (hRF : RicciFlow.Geometry.IsRicciFlowOn (rescaleChartMetric d) (rescaleChartTimes d))
    (hheat : RescaleChartHeat d) (hconj : RescaleChartConjugate d) (p : d.Carrier × d.times) :
    parabolicPreSpaceTime F lam 0 (d.toSpaceTime p) ∈
      range (rescaleChart d hRF hheat hconj).toSpaceTime := by
  obtain ⟨y, t'⟩ := p
  have hτ : (t' : ℝ) / (lam : ℝ) ^ 2 ∈ rescaleChartTimes d := by
    change (lam : ℝ) ^ 2 * ((t' : ℝ) / (lam : ℝ) ^ 2) ∈ d.times
    rw [mul_div_cancel₀ _ (sq_scale_pos (c := lam)).ne']
    exact t'.2
  refine ⟨(y, ⟨_, hτ⟩), ?_⟩
  have key : ∀ b : d.times, b = t' →
      (⟨parabolicPreTime (⟨(b : ℝ), d.times_subset b.2⟩ : parabolicTimes I lam 0),
        (F.parabolicRescaleEquiv lam 0 _).symm (d.slice b y)⟩ : F.SpaceTime) =
        parabolicPreSpaceTime F lam 0 (d.toSpaceTime (y, t')) := by
    rintro b rfl
    rfl
  exact (spaceTime_mk_sliceCongr_eq F (rescaleChart_preTime_eq d ⟨_, hτ⟩) _).trans
    (key ⟨(lam : ℝ) ^ 2 * ((t' : ℝ) / (lam : ℝ) ^ 2), hτ⟩
      (Subtype.ext (mul_div_cancel₀ _ (sq_scale_pos (c := lam)).ne')))

end MetricFlowRescaleChartAux

open MetricFlowRescaleChartAux

/-- **Child (c3) of (b2-i): heat field (4) of the scaled chart.**
In TeX: if $u$ is a bounded heat flow on $\mathcal X|_{\tilde I}$, then
$u'_{t'} = u_{\lambda^{-2}t'} \circ (\text{slice identification})$ is a bounded heat flow on
$\mathcal X^{\lambda,0}|_{\lambda^2 \tilde I}$, so $v'(t', y) = u'_{t'}(\psi'_{t'}(y))$ solves
$\partial_{t'} v' = \Delta_{g'_{t'}} v'$, hence $v(t, y) = v'(\lambda^2 t, y)$ solves
$\partial_t v = \lambda^2 \Delta_{g'_{\lambda^2 t}} v' = \Delta_{g_t} v$.
*Why true:* the c = 1 analogue is `shiftChartHeat` (CentredRegularRicciTransportProof.lean);
here the heat flow transfer is `shiftHeatFlow` with general scale
(`map_symm_parabolicRescale_kernel` holds for every `c`), `λ² J` inherits order-connectedness
and left-openness, and the new ingredient is `Δ_{λ⁻² g'} = λ² Δ_{g'}` (Laplacian of a scaled
metric) with the chain rule in time.
*Size:* 120–200 lines. -/
def MetricFlowRescaleChartHeatStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam]
    (d : (F.parabolicRescale lam 0).RegularChart), RescaleChartHeat d

/-- **Child (c4) of (b2-i): conjugate heat field (5) of the scaled chart.**
In TeX: for a conjugate heat flow $\mu$ on $\mathcal X|_{\tilde I}$, its rescaling
$\mu^{\lambda,0}$ (`ConjugateHeatFlow.parabolicRescale`) pulls back by $\psi'$ to $v'\,dg'$; since
$dg_t = \lambda^{-n} dg'_{\lambda^2 t}$, $\psi_t^*\mu_t = v_t\,dg_t$ with
$v(t, y) = \lambda^{n} v'(\lambda^2 t, y) \ge 0$, and
$-\partial_t v = \Delta_{g_t} v + \tfrac12 \mathrm{tr}_{g_t}(\partial_t g_t) v$ because both
sides are $\lambda^{n+2}$ times the corresponding terms for $(g', v')$ at $\lambda^2 t$.
*Why true:* the c = 1 analogue is `shiftChartConjugate`; the new ingredients are the volume
scaling `riemannianVolumeMeasure (c g) = c^{n/2} riemannianVolumeMeasure g`, the Laplacian
scaling and `traceTimeDerivMetric` of `t ↦ c⁻¹ g_{c t}` being `c` times that of `g` at `c t`.
*Size:* 150–250 lines. -/
def MetricFlowRescaleChartConjugateStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (lam : ℝ≥0) [NeZero lam]
    (d : (F.parabolicRescale lam 0).RegularChart), RescaleChartConjugate d

/-- **(b2-i) `MetricFlowRescaleChartStatement` over the chart-field children (c2)–(c4)**
((c1) open embedding and the local isometry proved). -/
theorem metricFlowRescaleChart_of_children (hRF : RicciFlowParabolicRescaleStatement)
    (hheat : MetricFlowRescaleChartHeatStatement)
    (hconj : MetricFlowRescaleChartConjugateStatement) : MetricFlowRescaleChartStatement := by
  intro I F lam _ d
  have hRFd : RicciFlow.Geometry.IsRicciFlowOn (rescaleChartMetric d) (rescaleChartTimes d) :=
    hRF d.dim d.Carrier d.metric d.times ((lam : ℝ) ^ 2) sq_scale_pos d.isRicciFlowOn
  refine ⟨rescaleChart d hRFd (hheat F lam d) (hconj F lam d), rfl, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact parabolicPreSpaceTime_mem_range_rescaleChart d hRFd _ _ p

/-- **(F) over Assumption 15.6 at `Δ = 4`, (W), (R1) and the chart-field children (c2)–(c4)** of
(b2-i). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_rescaleChartChildren
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hRF : RicciFlowParabolicRescaleStatement) (hheat : MetricFlowRescaleChartHeatStatement)
    (hconj : MetricFlowRescaleChartConjugateStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_scaleChart hcsr hW hR1
    (metricFlowRescaleChart_of_children hRF hheat hconj)

/-- **(F) over Assumption 15.6 at `Δ = 4`, (W), (R1) and the field children (c3), (c4)** of
(b2-i) ((c2) proved by `ricciFlowParabolicRescale`). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_rescaleChartFields
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hheat : MetricFlowRescaleChartHeatStatement)
    (hconj : MetricFlowRescaleChartConjugateStatement) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_rescaleChartChildren hcsr hW hR1
    ricciFlowParabolicRescale hheat hconj

end RicciFlow.Bamler.Structure
