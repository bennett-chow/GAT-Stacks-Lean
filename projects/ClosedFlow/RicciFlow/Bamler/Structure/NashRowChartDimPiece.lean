/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowPrimeChart
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingIntervalTopology
import RicciFlow.Bamler.MetricFlow.ParabolicTopology

/-! # Every regular chart of a restriction-branch support row has dimension `dim E`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.11 and Theorem 3.36 (last
assertion); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5304 (`Lem_tdrrm`).

Let `ρ : NashSupportRow' E τ₀ Y₀ P` be a restriction-branch row over an order-connected ambient
set `I` without least element: `P` is the support pair of the conjugate heat kernel
`ν = ν_{(top, pole)}` of a Ricci flow `(M, g_t)_{t ∈ D}` on a closed manifold modelled on `E`,
restricted to `I ⊆ D`.

* `NashSupportRow'.exists_regularChart_dim_of_eq`: through every point `z` of `P` at a time
  `< top` with an earlier time of `I` passes a `dim E`-dimensional regular chart of `P`: the
  identity chart of the model-changed Ricci flow on `I ∩ (c, top)`, carried through the support
  identification (`ν` has full support before `top`) and lifted from the open time set
  `I ∩ (c, top)` (as in `NashSupportRow'.exists_regularChart_of_eq`, without its bounds).
* `NashSupportRow'.exists_lt_time_of_mem_nhds`: every neighbourhood of a point `x` of `P` in the
  natural topology contains a point at an earlier time. The curve `t ↦ (t, x)` of the Ricci flow
  is continuous in its natural topology (Theorem 3.36,
  `continuousOn_evolvingIntervalProdToSpaceTime`),
  so it enters each parabolic ball of `x`; the parabolic balls of the support pair are those of
  the flow (`mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff`), and `x.point` lies in
  the full support at earlier times. In particular a chart with time set `{top}` (whose image is
  the isolated point `(top, pole)` if it were open) does not exist.
* `NashSupportRow'.regularChart_dim_eq`: hence every regular chart of `P` with a point has
  dimension `dim E`: an open chart image contains a point at an earlier time, where the identity
  chart passes, and two regular charts through one point have the same dimension.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **A `dim E`-dimensional chart through every point of a row before the pole time**, for any
pair `P'` equal to the restricted support pair, at a point `z` with an earlier time of `I`. -/
theorem exists_regularChart_dim_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (hIo : I.OrdConnected)
    (z : P'.flow.SpaceTime) (hz : (z.time : ℝ) < ρ.top) (hc : ∃ c ∈ I, c < (z.time : ℝ)) :
    ∃ (ψ : P'.flow.RegularChart) (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧ ψ.dim = Module.finrank ℝ E := by
  subst hP'
  obtain ⟨c, hcI, hcz⟩ := hc
  have hT : IsGreatest ρ.D ρ.top := ρ.isGreatest
  have hcD : c ∈ ρ.D := ρ.ambient_subset hcI
  let J' : Set ℝ := I ∩ Ioo c ρ.top
  have hJ'c : OrdConnected J' := hIo.inter ordConnected_Ioo
  have hJ'P : J' ⊆ I ∩ ρ.D := fun s hs => ⟨hs.1, ρ.ambient_subset hs.1⟩
  have hJ's : J' ⊆ ρ.D := fun s hs => ρ.ambient_subset hs.1
  have hIcc : Icc c ρ.top ⊆ ρ.D := ρ.ordConnected.out hcD hT.1
  have hJ'I : J' ⊆ Icc c ρ.top := fun s hs => Ioo_subset_Icc_self hs.2
  have hct : c < ρ.top := hcz.trans hz
  have hJ'l : ∀ s ∈ J', ∃ s' ∈ J', s' < s := by
    intro s hs
    have h1 : c < s := hs.2.1
    have h2 : s < ρ.top := hs.2.2
    exact ⟨(c + s) / 2, ⟨hIo.out hcI hs.1 ⟨by linarith, by linarith⟩, by linarith,
      by linarith⟩, by linarith⟩
  have htJ : (z.time : ℝ) ∈ J' := ⟨z.time.2.1, hcz, hz⟩
  have hflowI := ρ.isRicciFlowOn.mono hIcc
  have hflowE := ρ.isRicciFlowOn.mono hJ's
  have hKE := ρ.isKernel.mono hJ's
  have hflowR := (isRicciFlowOn_modelChanged hct hflowI).mono hJ'I
  have hKR := (isEvolvingHeatKernelOn_modelChanged (ρ.isKernel.mono hIcc)
    hflowI.metric_local_extension).mono hJ'I
  let O := metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
  let ν := O.conjugateHeatKernelOfGreatest hT ρ.pole
  have hfull : ∀ s : J', (ν.probability ⟨s, hJ's s.2⟩ :
      Measure (O.Slice ⟨s, hJ's s.2⟩)).support = univ := by
    intro s
    have hsT : (⟨s, hJ's s.2⟩ : ρ.D) < ⟨ρ.top, hT.1⟩ :=
      show (s : ℝ) < ρ.top from s.2.2.2
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨ρ.top, hT.1⟩ hsT]
    unfold O metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ hsT
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR)
      (ρ.supportPair.flow.restrict hJ'P) :=
    (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry ν hJ's hfull).symm
  have hopen : IsOpen (Subtype.val ⁻¹' J' : Set (I ∩ ρ.D : Set ℝ)) := by
    have he : (Subtype.val ⁻¹' J' : Set (I ∩ ρ.D : Set ℝ)) = Subtype.val ⁻¹' Ioo c ρ.top := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨t.2.1, h⟩⟩
    rw [he]
    exact isOpen_Ioo.preimage continuous_subtype_val
  have hleft : ∀ s : J', IsLeftAccumulationTime J' s := by
    intro s
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c s
    obtain ⟨s', hs', hss⟩ := hJ'l s s.2
    exact ⟨⟨s', hs'⟩, hss⟩
  let ψ : ρ.supportPair.flow.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  exact ⟨ψ, (z.point.val : ModelChanged E ρ.M), htJ, rfl, rfl⟩

/-- Membership in a parabolic neighbourhood of a time restriction is membership in the
parabolic neighbourhood of the flow. -/
theorem _root_.Bamler.MetricFlow.mem_parabolicNeighborhood_restrict_iff {D X : Set ℝ}
    (F : MetricFlow.{u} D) (hX : X ⊆ D) (x y : (F.restrict hX).SpaceTime) (A Tm Tp : ℝ≥0)
    (hb : (x.time : ℝ) - Tm ∈ X) :
    y ∈ (F.restrict hX).parabolicNeighborhood x A Tm Tp hb ↔
      (⟨⟨y.time, hX y.time.2⟩, y.point⟩ : F.SpaceTime) ∈
        F.parabolicNeighborhood ⟨⟨x.time, hX x.time.2⟩, x.point⟩ A Tm Tp (hX hb) :=
  Iff.rfl

/-- **Parabolic balls of a restricted support pair from those of the flow.** A point `y` of the
support pair of `μ`, restricted to `X`, lies in the parabolic ball of `x` if its underlying point
of `F` lies in the parabolic ball of the underlying point of `x`. -/
theorem _root_.Bamler.MetricFlowPair.mem_parabolicBall_restrictSupport_of_mem {D X : Set ℝ}
    {F : MetricFlow.{u} D} (μ : F.ConjugateHeatFlow) (hX : X ⊆ D)
    (x y : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).SpaceTime) (r : ℝ≥0)
    (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ X)
    (h : (⟨⟨y.time, hX y.time.2⟩, y.point.val⟩ : F.SpaceTime) ∈
      F.parabolicBall ⟨⟨x.time, hX x.time.2⟩, x.point.val⟩ r (hX hb)) :
    y ∈ ((ofConjugateHeatFlowSupport μ).flow.restrict hX).parabolicBall x r hb :=
  (mem_parabolicNeighborhood_restrict_iff _ hX x y r _ _ hb).2
    ((mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff μ _ _ r _ _ (hX hb)).2 h)

/-- **A restricted support pair point approached from the past.** If `x.time` is a
left-accumulation time of `X` and every parabolic ball of the underlying point of `x` in `F`
contains a point of the support of `μ` at an earlier time of `X`, then every neighbourhood of
`x` contains a point at an earlier time. -/
theorem _root_.Bamler.MetricFlowPair.exists_lt_time_of_mem_nhds_restrictSupport {D X : Set ℝ}
    {F : MetricFlow.{u} D} (μ : F.ConjugateHeatFlow) (hX : X ⊆ D)
    (x : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).SpaceTime)
    (hacc : IsLeftAccumulationTime X x.time)
    (hball : ∀ r : ℝ≥0, 0 < r → ∀ hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ X,
      ∃ t, ∃ htX : t ∈ X, t < x.time ∧ ∃ z : F.Slice ⟨t, hX htX⟩,
        ∃ _ : z ∈ (μ.probability ⟨t, hX htX⟩ : Measure (F.Slice ⟨t, hX htX⟩)).support,
          (⟨⟨t, hX htX⟩, z⟩ : F.SpaceTime) ∈
            F.parabolicBall ⟨⟨x.time, hX x.time.2⟩, x.point.val⟩ r (hX hb))
    {U : Set ((ofConjugateHeatFlowSupport μ).flow.restrict hX).SpaceTime} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, (y.time : ℝ) < x.time := by
  obtain ⟨r, hr, hb, hsub⟩ := (MetricFlow.mem_nhds_iff_exists_parabolicBall _ x hacc U).1 hU
  obtain ⟨t, htX, htx, z, hz, hmem⟩ := hball r hr hb
  exact ⟨⟨⟨t, htX⟩, ⟨z, hz⟩⟩,
    hsub (mem_parabolicBall_restrictSupport_of_mem μ hX x ⟨⟨t, htX⟩, ⟨z, hz⟩⟩ r hb hmem), htx⟩

/-- **The worldline of a point is continuous in the natural topology** of the Ricci flow of a
row, at every time `t₀` with an earlier time (Theorem 3.36, last assertion, on a window). -/
theorem continuousAt_worldline (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (q : ρ.M) {s₀ t₀ : ℝ}
    (hs₀ : s₀ ∈ ρ.D) (ht₀ : t₀ ∈ ρ.D) (hs₀t₀ : s₀ < t₀) :
    ContinuousAt (fun t : ρ.D => (⟨t, q⟩ :
      (metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).SpaceTime))
      ⟨t₀, ht₀⟩ := by
  obtain ⟨d, hd, W, hWo, hxW, hWsub, hWl⟩ :=
    exists_window_of_ordConnected ρ.ordConnected hs₀ ht₀ hs₀t₀
  have hxd : t₀ ≤ d := (hWsub ⟨ht₀, hxW⟩).2
  have hcon : ContinuousOn (fun w : ρ.M × ρ.D => (⟨w.2, w.1⟩ :
      (metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).SpaceTime))
      {w : ρ.M × ρ.D | (w.2 : ℝ) ∈ ρ.D ∩ W} := by
    unfold metricFlowOfRicciFlowOn
    exact continuousOn_evolvingIntervalProdToSpaceTime ρ.ordConnected _ _ _ hs₀ hd
      (hs₀t₀.le.trans hxd) (hWsub.trans Ioc_subset_Icc_self) hWl
  have hWn : {w : ρ.M × ρ.D | (w.2 : ℝ) ∈ ρ.D ∩ W} ∈ 𝓝 (q, (⟨t₀, ht₀⟩ : ρ.D)) :=
    mem_of_superset ((hWo.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds hxW)
      fun w hw => ⟨w.2.2, hw⟩
  exact (hcon.continuousAt hWn).comp (Continuous.prodMk_right q).continuousAt

/-- **The worldline enters every parabolic ball from the past**: for `t₀` a left-accumulation
time of `I`, every parabolic ball of `(t₀, q)` in the Ricci flow of a row contains `(t, q)` for
some `t ∈ I` with `t < t₀`. -/
theorem exists_mem_parabolicBall_worldline (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (q : ρ.M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ ρ.D) (hacc : IsLeftAccumulationTime I t₀) (r : ℝ≥0) (hr : 0 < r)
    (hb : t₀ - (r ^ 2 : ℝ≥0) ∈ ρ.D) :
    ∃ t, ∃ htI : t ∈ I, t < t₀ ∧
      (⟨⟨t, ρ.ambient_subset htI⟩, q⟩ :
        (metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).SpaceTime) ∈
      (metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).parabolicBall
        ⟨⟨t₀, ht₀⟩, q⟩ r hb := by
  obtain ⟨s₀, hs₀, -, hs₀t₀⟩ := hacc 1 one_pos
  have hcont := ρ.continuousAt_worldline q (ρ.ambient_subset hs₀) ht₀ hs₀t₀
  have hball := (metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn
    ρ.isKernel).parabolicBall_mem_nhds ⟨⟨t₀, ht₀⟩, q⟩ r hr hb
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds hball)
  obtain ⟨t, htI, htl, htu⟩ := hacc ε hε
  refine ⟨t, htI, htu, hεsub ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  change -ε < t - t₀ ∧ t - t₀ < ε
  constructor <;> linarith

/-- **The conjugate heat kernel of a row has full support before the pole time.** -/
theorem mem_support_kernelOfGreatest (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (q : ρ.M) {t : ℝ}
    (htD : t ∈ ρ.D) (ht : t < ρ.top) :
    q ∈ (((metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
      ).conjugateHeatKernelOfGreatest ρ.isGreatest ρ.pole).probability ⟨t, htD⟩ :
        Measure ((metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
          ).Slice ⟨t, htD⟩)).support := by
  have hsT : (⟨t, htD⟩ : ρ.D) < ⟨ρ.top, ρ.isGreatest.1⟩ := ht
  rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨ρ.top, ρ.isGreatest.1⟩ hsT]
  unfold metricFlowOfRicciFlowOn
  rw [sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ hsT]
  exact mem_univ _

/-- **No point of a row is isolated from the past**: for any pair `P'` equal to the restricted
support pair, every neighbourhood of a point `x` (in the natural topology) contains a point at
an earlier time, when `I` is order-connected without least element. -/
theorem exists_lt_time_of_mem_nhds (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (hIo : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : P'.flow.SpaceTime) {U : Set P'.flow.SpaceTime}
    (hU : U ∈ 𝓝 x) : ∃ y ∈ U, (y.time : ℝ) < x.time := by
  subst hP'
  have hT : IsGreatest ρ.D ρ.top := ρ.isGreatest
  have hxI : (x.time : ℝ) ∈ I := x.time.2.1
  have hxD : (x.time : ℝ) ∈ ρ.D := x.time.2.2
  obtain ⟨s₀, hs₀, hs₀x⟩ := hIl _ hxI
  have hs₀D : s₀ ∈ ρ.D := ρ.ambient_subset hs₀
  have hacc : IsLeftAccumulationTime (I ∩ ρ.D) x.time :=
    MetricFlow.isLeftAccumulationTime_of_ordConnected (hIo.inter ρ.ordConnected) x.time
      ⟨⟨s₀, hs₀, hs₀D⟩, hs₀x⟩
  have haccI : IsLeftAccumulationTime I x.time :=
    MetricFlow.isLeftAccumulationTime_of_ordConnected hIo ⟨x.time, hxI⟩ ⟨⟨s₀, hs₀⟩, hs₀x⟩
  refine exists_lt_time_of_mem_nhds_restrictSupport _ inter_subset_right x hacc ?_ hU
  intro r hr hb
  obtain ⟨t, htI, htu, hmem⟩ :=
    ρ.exists_mem_parabolicBall_worldline x.point.val hxD haccI r hr hb.2
  have htD : t ∈ ρ.D := ρ.ambient_subset htI
  exact ⟨t, ⟨htI, htD⟩, htu, x.point.val,
    ρ.mem_support_kernelOfGreatest x.point.val htD (htu.trans_le (hT.2 hxD)), hmem⟩

/-- **Every regular chart with a point of a restriction-branch row has dimension `dim E`**, when
the ambient times `I` are order-connected without least element. -/
theorem regularChart_dim_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (hIo : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (c : P.flow.RegularChart) (p : c.Carrier × c.times) :
    c.dim = Module.finrank ℝ E := by
  obtain ⟨w, ⟨q, rfl⟩, hw⟩ := ρ.exists_lt_time_of_mem_nhds ρ.realize.1 hIo hIl
    (c.toSpaceTime p) (c.isOpen_range_toSpaceTime.mem_nhds (mem_range_self p))
  have hpD : (p.2 : ℝ) ∈ ρ.D := ρ.ambient_subset (P.subset (c.times_subset p.2.2))
  have hqtop : ((c.toSpaceTime q).time : ℝ) < ρ.top := hw.trans_le (ρ.isGreatest.2 hpD)
  obtain ⟨s, hs, hsq⟩ := hIl _ (P.subset (c.times_subset q.2.2))
  obtain ⟨ψ, y, ht, hψ, hdim⟩ := ρ.exists_regularChart_dim_of_eq ρ.realize.1 hIo
    (c.toSpaceTime q) hqtop ⟨s, hs, hsq⟩
  exact (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c ψ q.2.2 ht hψ.symm).trans hdim

end NashSupportRow'

end RicciFlow.Bamler.Structure
