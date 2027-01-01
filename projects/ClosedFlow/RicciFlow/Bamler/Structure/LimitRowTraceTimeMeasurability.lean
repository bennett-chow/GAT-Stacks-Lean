/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowChartBoxTraceLeaves
import RicciFlow.Bamler.Entropy.PointedScalarSoliton
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarEarlyAnchorSplit
import RicciFlow.Bamler.Variance.CenterBallConcentration
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # (2b-box-m-t): time measurability of the row trace slice integrals (J757)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613).

* `limitRowTraceSliceTimeMeasurability : LimitRowTraceSliceTimeMeasurabilityStatement E`, PROVED.
  With `τ = -t > 0` and `s = T - τ`, the row trace integrand is
  `τ (R + Δf - n/(2τ))² = τ⁻¹ B²`, `B = τ (R + Δf) - n/2 = kernelSolitonTrace`
  (`limitRowTraceSliceIntegrand_eq_kernelSolitonTrace`). On `[T - A, T]` the row is a smooth
  Ricci flow with the full kernel, so `B` is jointly continuous on `(T - A, T) × M`
  (`kernelSolitonTrace_continuousOn`) and the moving kernel integral
  `s ↦ ∫ (T - s)⁻¹ B² dν_s` is continuous on `(T - A, T)`
  (`IsEvolvingHeatKernel.continuousOn_conjugate_moving_integral`). The slice integrand is
  continuous on the compact `M` and `ν_s` is a probability, so the lower integral is
  `ofReal` of the Bochner integral; the slice integrals are therefore continuous on `(a, b)`,
  hence a.e.-measurable.
* `weakBckwdsDevSlabPotentialSelfSimilar : WeakBckwdsDevSlabPotentialSelfSimilarStatement E`,
  (G-b) CLOSED: J748's `weakBckwdsDevSlabPotentialSelfSimilar_of_time` with the above.
* `weakBckwdsDevEarlyKernelCentre : WeakBckwdsDevEarlyKernelCentreStatement E`, (P-a1) PROVED
  (J750, `WeakBckwdsDevSlabFarEarlyAnchorSplit.lean`): `R₁ = √(5 · 133 Hₙ)`, an `H_n`-centre
  of `ν_{z, s₀; T-133}` and the second-moment ball bound; dimension `0` is a point. Hence
  `weakBckwdsDevSlabFarEarlyAnchor_of_centreAnchor`: (P-a) over (P-a2) alone.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, unproved (g)-type Statement, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport` (only transitively, through J716's host), `Thm1569TensorStatement`,
`pointedNashBasicProperties_on_interval`, `Thm1569PoleNashConvergenceStatement`,
`Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`, spine box, `d_s|ℛ = d_g` or time-shift
invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Measurability

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The row trace integrand through the scalar soliton trace.** With `τ = -t ≠ 0`,
`τ (R + Δf - n/(2τ))² = τ⁻¹ (τ (R + Δf) - n/2)²`. -/
theorem limitRowTraceSliceIntegrand_eq_kernelSolitonTrace {Y : ℝ} (X : LimitRow.{u} E Y)
    {t : ℝ} (ht : t ≠ 0) (x : X.M) :
    limitRowTraceSliceIntegrand X t x = ENNReal.ofReal ((X.T - (X.T - -t))⁻¹ *
      (kernelSolitonTrace X.S.base.metric X.K (X.T - -t) X.T X.p x) ^ 2) := by
  unfold limitRowTraceSliceIntegrand kernelSolitonTrace limitRowTraceValue
  congr 1
  have h : -t ≠ 0 := neg_ne_zero.mpr ht
  rw [sub_sub_cancel]
  field_simp
  ring

variable (E) in
/-- **(2b-box-m-t) PROVED.** The row trace slice integrals are continuous in time on `(a, b)`
(moving kernel integral of the jointly continuous `τ⁻¹ B²`), hence a.e.-measurable. -/
theorem limitRowTraceSliceTimeMeasurability :
    LimitRowTraceSliceTimeMeasurabilityStatement.{u} E := by
  intro Y X A a b hA hslab haA hab hb0
  have hlt : X.T - A < X.T := sub_lt_self _ hA
  have hK := X.kernel _ _ hlt hslab
  have hS : IsSolutionOn X.S := X.flow.isSolutionOn_of_ordConnected X.interval hlt hslab
  have hg : MetricFamilyLocallySmoothOn X.S.base.metric (X.T - A) X.T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn X.flow.metric_local_extension hslab
  have hcar : Ioo (X.T - A) X.T ⊆ X.D.carrier := Ioo_subset_Icc_self.trans hslab
  have htr := kernelSolitonTrace_continuousOn X.S hS hK hg le_rfl hcar X.p
  have hF : ContinuousOn (Function.uncurry fun (s : ℝ) (x : X.M) => (X.T - s)⁻¹ *
      (kernelSolitonTrace X.S.base.metric X.K s X.T X.p x) ^ 2)
      (Ioo (X.T - A) X.T ×ˢ univ) := by
    refine ((continuousOn_const.sub continuous_fst.continuousOn).inv₀ ?_).mul (htr.pow 2)
    rintro ⟨s, x⟩ ⟨hs, -⟩
    exact (sub_pos.mpr hs.2).ne'
  have hI := hK.continuousOn_conjugate_moving_integral hg hlt le_rfl X.p Ioo_subset_Icc_self _ hF
  have hmaps : MapsTo (fun t : ℝ => X.T - -t) (Ioo a b) (Ioo (X.T - A) X.T) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htc : Continuous fun t : ℝ => X.T - -t := continuous_const.sub continuous_neg
  have hc := ENNReal.continuous_ofReal.comp_continuousOn (hI.comp htc.continuousOn hmaps)
  refine (hc.aemeasurable measurableSet_Ioo).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
  have hs := hmaps ht
  have hprob := hK.isProbabilityMeasure_conjugate hs.1.le hs.2.le le_rfl X.p
  have hFc : Continuous fun x : X.M => (X.T - (X.T - -t))⁻¹ *
      (kernelSolitonTrace X.S.base.metric X.K (X.T - -t) X.T X.p x) ^ 2 :=
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hs, mem_univ x⟩
  have hint := hFc.integrable_of_hasCompactSupport (μ := conjugateKernelMeasure
    X.S.base.metric X.K X.T X.p (X.T - -t)) (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᵐ[conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T - -t)]
      fun x : X.M => (X.T - (X.T - -t))⁻¹ *
        (kernelSolitonTrace X.S.base.metric X.K (X.T - -t) X.T X.p x) ^ 2 :=
    Eventually.of_forall fun x =>
      mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hs.2).le) (sq_nonneg _)
  simp only [Function.comp_apply, limitRowSliceMeasure]
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr fun x => ?_
  rw [limitRowTraceSliceIntegrand_eq_kernelSolitonTrace X (by linarith [ht.2]) x]

end Measurability

variable (E) in
/-- **(G-b) CLOSED.** `WeakBckwdsDevSlabPotentialSelfSimilarStatement` (hDevWA side; no CSR):
J748's `weakBckwdsDevSlabPotentialSelfSimilar_of_time` with the proved (2b-box-m-t). -/
theorem weakBckwdsDevSlabPotentialSelfSimilar :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_time (limitRowTraceSliceTimeMeasurability E)

/-! ## (P-a1): a kernel centre at `T - 133` -/

section EarlyKernelCentre

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- A connected manifold modelled on a zero-dimensional space is a point: every chart source is
a singleton, so the topology is discrete. -/
theorem chartedSpace_subsingleton_of_finrank_eq_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [PreconnectedSpace N] (h : Module.finrank ℝ E = 0) : Subsingleton N := by
  have hE : Subsingleton E := Module.finrank_zero_iff.mp h
  have hd : DiscreteTopology N := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    have hsrc : (chartAt E x).source = {x} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨mem_chart_source E x, fun y hy => ?_⟩
      exact (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _)
    rw [← hsrc]
    exact (chartAt E x).open_source
  exact ⟨fun a b => isPreconnected_univ.subsingleton (mem_univ a) (mem_univ b)⟩

/-- **`H_n`-centres at every slice of a regular kernel slab, at any pole time** (Bamler II,
`Prop_exist_H-center`): `exists_isHnCenter_of_regular` with the pole time `t ≤ T` free. -/
theorem ClosedUnitRicciSource.exists_isHnCenter_of_regular_le (X : ClosedUnitRicciSource.{u} E)
    (hn : 0 < Module.finrank ℝ E) (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    {s t : ℝ} (has : X.kernelStart ≤ s) (hst : s ≤ t) (htT : t ≤ X.time) (x : X.data.M) :
    ∃ z : X.data.M, IsHnCenter X.data.S.base.metric X.kernel x t s z := by
  let S := X.data.S
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time, ∀ (y : X.data.M) (w : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (S.base.metric r) y w w ≤
        deriv (fun q => (S.base.metric q).inner y w w) r := by
    intro r hr y w
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ y w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  exact X.isKernel.exists_isHnCenter hg hSR has hst htT x

variable (E) in
/-- **(P-a1) PROVED.** `R₁ = √(5 · 133 Hₙ)`: an `H_n`-centre `c` of `ν_{z, s₀; T-133}`
(`exists_isHnCenter_of_regular_le`) has `ν(B(c, R₁)) ≥ 1 - Hₙ (s₀ - (T - 133)) / R₁² ≥ 4/5`
(`IsHnCenter.one_sub_variance_div_le_ball_mass`); in dimension `0` the manifold is a point. -/
theorem weakBckwdsDevEarlyKernelCentre : WeakBckwdsDevEarlyKernelCentreStatement.{u} E := by
  have hH := Hn_pos (Module.finrank ℝ E)
  have hR₁ : 0 < Real.sqrt (5 * (Hn (Module.finrank ℝ E) * 133)) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨_, hR₁, ?_⟩
  intro X hJ hstart s₀ hs₀ z
  have hst : X.time - 133 < s₀ := by linarith [hs₀.1]
  have htb : s₀ ≤ X.time := hs₀.2
  have hprob := X.isKernel.isProbabilityMeasure_conjugate hstart hst.le htb z
  have h45 : (4 / 5 : ℝ≥0∞) = ENNReal.ofReal (4 / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn | hn
  · have := chartedSpace_subsingleton_of_finrank_eq_zero (N := X.data.M) hn
    refine ⟨z, ?_⟩
    have huniv : {w | weakBckwdsDevDist X (X.time - 133) z w <
        Real.sqrt (5 * (Hn (Module.finrank ℝ E) * 133))} = univ := by
      ext w
      rw [Subsingleton.elim w z]
      simpa only [mem_ofPred_eq, mem_univ, iff_true, weakBckwdsDevDist, riemannianEDistOf_self,
        ENNReal.toReal_zero] using hR₁
    rw [huniv, measure_univ]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  · obtain ⟨c, hc⟩ := X.exists_isHnCenter_of_regular_le hn hJ hstart hst.le htb z
    refine ⟨c, ?_⟩
    have hball := hc.one_sub_variance_div_le_ball_mass X.isKernel hstart htb hR₁
    have hsq : Real.sqrt (5 * (Hn (Module.finrank ℝ E) * 133)) ^ 2 =
        5 * (Hn (Module.finrank ℝ E) * 133) := Real.sq_sqrt (by positivity)
    rw [hsq] at hball
    have hle : (4 / 5 : ℝ) ≤ 1 - Hn (Module.finrank ℝ E) * (s₀ - (X.time - 133)) /
        (5 * (Hn (Module.finrank ℝ E) * 133)) := by
      have h1 : Hn (Module.finrank ℝ E) * (s₀ - (X.time - 133)) ≤
          Hn (Module.finrank ℝ E) * 133 := mul_le_mul_of_nonneg_left (by linarith) hH.le
      have h2 : Hn (Module.finrank ℝ E) * (s₀ - (X.time - 133)) /
          (5 * (Hn (Module.finrank ℝ E) * 133)) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hsub : riemannianBallOf (X.data.S.base.metric (X.time - 133)) c
        (Real.sqrt (5 * (Hn (Module.finrank ℝ E) * 133))) ⊆
        {w | weakBckwdsDevDist X (X.time - 133) c w <
          Real.sqrt (5 * (Hn (Module.finrank ℝ E) * 133))} :=
      fun w hw => ENNReal.toReal_lt_of_lt_ofReal hw
    rw [h45]
    refine le_trans ?_ (measure_mono hsub)
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hle.trans hball

/-- **(P-a) over (P-a2) alone.** J750's `weakBckwdsDevSlabFarEarlyAnchor_of_children` with the
proved (P-a1). -/
theorem weakBckwdsDevSlabFarEarlyAnchor_of_centreAnchor
    (h2 : WeakBckwdsDevSlabFarEarlyCentreAnchorStatement.{u} E) :
    WeakBckwdsDevSlabFarEarlyAnchorStatement.{u} E :=
  weakBckwdsDevSlabFarEarlyAnchor_of_children (weakBckwdsDevEarlyKernelCentre E) h2

end EarlyKernelCentre

end RicciFlow.Bamler.Structure
