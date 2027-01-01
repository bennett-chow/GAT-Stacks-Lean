/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice
import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! # Ricci flatness of the static limit of a row-slice presentation

Proof of `RowSliceRicciFlatStatement` (Bamler III, arXiv:2009.03243v2, proof of
`Thm_limit_from_almost_cone`, first paragraph).

The field `metric_converges` of a `RowSlicePresentation` gives, in every chart and on
every compact set of the chart target, joint `C^p` convergence for all `p` of the
pulled back row metrics `g_i(t_i + σ)` on a time window `σ ∈ [-η, η]` to the
`σ`-independent limit metric. The proof uses only this field, the chart fields and the
Ricci flow equation of the rows on their regular band:

* `∂_σ g_i(t_i + σ)(dψ v, dψ w) = -2 Ric_{g_i(t_i)}(dψ v, dψ w)` at `σ = 0`, and the
  `σ`-derivative converges to that of the static limit, which is zero;
* by naturality, `Ric_{g_i(t_i)}(dψ e_l, dψ e_m)` is the jet expression `jetRicci` of the
  two-jet of the pulled back Gram matrix, which converges to the jet expression of the
  limit, that is to `Ric_∞(dc⁻¹ e_l, dc⁻¹ e_m)`.

Hence all chart components of `Ric_∞` vanish. The almost-static clause is not needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure.ChartScalar

open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection (chartLeviCivitaGoodSet
  chartLeviCivitaGoodSet_eq_extChartAt_source ricciTensor_chartBasisVec_alpha_eq)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Naturality of the Ricci tensor in a local parametrization.** If `ψ : V → M` is
smooth with injective differential on an open set `U` and `dim V = dim M`, the Ricci
tensor of `g` at `ψ y₀` on `dψ e_l, dψ e_m` is the jet expression of the pulled back
coefficients. -/
theorem ricciTensor_mfderiv_eq_jetRicci (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ψ : V → M}
    {U : Set V} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {y₀ : V} (hy₀ : y₀ ∈ U)
    (l m : Fin (Module.finrank ℝ V)) :
    ricciTensor g (ψ y₀) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y₀ (chartModelBasis V l))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y₀ (chartModelBasis V m)) =
      jetRicci (chartModelBasis V)
        (jet2 (coefficientGram (DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ))
          y₀) l m := by
  let W : TopologicalSpace.Opens V := ⟨U, hU⟩
  let Ψ : W → M := fun x => ψ x
  have hΨ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ :=
    hψ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (v : V) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ x v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x v := by
    have hψx : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (x : V) :=
      ((hψ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : W → V) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hψx hval
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ ∘ Subtype.val) x v = _
    rw [h]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Subtype.val x v) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, V)) W x v]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x v w hvw => hinj x x.2 ((hdΨ x v).symm.trans (hvw.trans (hdΨ x w)))) hdim
  let h := DifferentialGeometry.localPullMetric g Ψ hloc
  let p : W := ⟨y₀, hy₀⟩
  have hpe : extChartAt 𝓘(ℝ, V) p p = y₀ := rfl
  have hgram (z : W) (l m : Fin (Module.finrank ℝ V)) :
      chartGramMatrix h p z l m =
        DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ (z : V)
          (chartModelBasis V l) (chartModelBasis V m) := by
    rw [chartGramMatrix_apply, chartBasisVecFiber_opens_model' W p z l,
      chartBasisVecFiber_opens_model' W p z m]
    refine (DifferentialGeometry.localPullMetric_inner g Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hev : chartGramPi h p =ᶠ[𝓝 y₀]
      coefficientGram (DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ) := by
    have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ, V)) p
    rw [hpe] at ht
    filter_upwards [ht] with y hy
    funext l m
    rw [chartGramPi_apply, chartGramOnE_def, hgram, extChartAt_opens_model_symm' W p hy,
      coefficientGram_apply]
  have hx : p ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, V)) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := 𝓘(ℝ, V)) p]
    exact mem_extChartAt_source p
  have h1 := ricciTensor_localPull g Ψ hloc p (chartModelBasis V l) (chartModelBasis V m)
  have h2 := ricciTensor_chartBasisVec_alpha_eq h p l m hx
  rw [chartBasisVecFiber_opens_model' W p p l, chartBasisVecFiber_opens_model' W p p m,
    ricci_eq_jet' h p (mem_extChartAt_target p) l m, hpe,
    jet2_congr_of_eventuallyEq hev] at h2
  rw [← h2, h1, hdΨ, hdΨ]

end RicciFlow.Bamler.Structure.ChartScalar

namespace RicciFlow.Bamler.Structure

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure.ChartScalar

universe u uE

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Ricci flow equation of a source at a regular time, as a two-sided derivative. -/
theorem ClosedUnitRicciSource.hasDerivAt_inner (X : ClosedUnitRicciSource.{u} E) {s : ℝ}
    (hs : s ∈ X.domain.regular) (x : X.data.M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    HasDerivAt (fun σ => (X.data.S.base.metric σ).inner x v w)
      (-2 * ricciTensor (X.data.S.base.metric s) x v w) s := by
  have h := X.data.isSolution.equation ⟨s, hs⟩ x v w
  have h' := h.hasDerivAt (X.domain.regular_mem_nhds hs)
  have e : ricciTensor (X.data.S.base.metric s) x v w =
      RicciAtFamily.toTensorField X.data.S.ricciAt s x v w :=
    (metricRicciAt_apply_eq_ricciTensor _ x v w).symm
  rw [e]
  exact h'

/-- A bilinear form on a tangent space vanishing on the image of a basis under an
injective endomorphism vanishes. -/
theorem metricRicciAt_eq_zero_of_basis {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (x : M)
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hL : Function.Injective L)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (EuclideanSpace ℝ (Fin 4)))
    (h : ∀ l m, ricciTensor g x (L (b l)) (L (b m)) = 0) :
    metricRicciAt g x = 0 := by
  let e := LinearEquiv.ofInjectiveEndo (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) hL
  let b' := b.map e
  have hb' (l) : b' l = L (b l) := rfl
  let R : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := ricciTensor g x
  have hR : ∀ v w : EuclideanSpace ℝ (Fin 4), R v w = 0 := by
    intro v w
    rw [← b'.sum_repr w, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    refine smul_eq_zero.mpr (Or.inr ?_)
    rw [← b'.sum_repr v, map_sum, _root_.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, _root_.smul_apply, hb', hb']
    exact smul_eq_zero.mpr (Or.inr (h i j))
  ext v
  have hv : v = vec2 (I := 𝓡 4) (x := x) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, metricRicciAt_apply_eq_ricciTensor]
  exact hR (v 0) (v 1)

/-- Near every point of the limit of a row-slice presentation the charts into the rows eventually
have injective differential: in a chart, the pulled back row metrics converge
uniformly to the limit metric, which is bounded below on unit vectors. -/
theorem RowSlicePresentation.eventually_injective_mfderiv_chart_nhds
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {t : ℕ → ℝ} (L : RowSlicePresentation X t) (q : L.Limit) :
    ∃ U ∈ 𝓝 q, ∀ᶠ i in atTop, ∀ q' ∈ U,
      Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i) q') := by
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) q
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit := chart_mem_atlas _ q
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hq : q ∈ c.source := mem_chart_source _ q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c q) (c.map_source hq)
  let K := Metric.closedBall (c q) (r / 2)
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  have hb := L.metric.contDiffOn_pullback_inner (r := 0) (s := ∞) zero_le
    (by rw [zero_add]; exact ENat.LEInfty.out) c.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc))
  let lam : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun p => limitMetricCoord L.metric c (0, p.1, p.2, p.2)
  have hlam : ContinuousOn lam (K ×ˢ Metric.sphere 0 1) := by
    have h1 := (hb.continuousOn.mono hKt).comp
      (continuousOn_fst (s := K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (fun p hp => (mem_prod.mp hp).1)
    exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  have hpos : ∀ p ∈ K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, 0 < lam p := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    have hv0 : v ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv
      exact zero_ne_one hv
    have hD : mfderiv (𝓡 4) (𝓡 4) c.symm z v ≠ 0 := fun h0 =>
      hv0 (hmd.symm.mfderiv_injective (hKt hz) (h0.trans (map_zero _).symm))
    exact L.metric.pos _ _ hD
  have hne : (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nonempty :=
    ⟨(c q, EuclideanSpace.single 0 1), Metric.mem_closedBall_self (by linarith),
      by simp⟩
  obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn hne hlam
  have hl₀ := hpos p₀ hp₀
  obtain ⟨k₀, hk₀⟩ := hconv 0 (lam p₀ / 2) (by linarith)
  have hKimg : IsCompact (c.symm '' K) := hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c q) (r / 2),
    inter_mem (c.open_source.mem_nhds hq)
      ((c.continuousAt hq).preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith))), ?_⟩
  filter_upwards [eventually_ge_atTop k₀, L.exhausts _ hKimg] with i hi hdomi
  rintro q' ⟨hq's, hq'b⟩
  have hzK : c q' ∈ K := Metric.ball_subset_closedBall hq'b
  have hzt : c q' ∈ c.target := c.map_source hq's
  have hsq : c.symm (c q') = q' := c.left_inv hq's
  have hdi : c.symm (c q') ∈ L.domain i := hdomi ⟨c q', hzK, rfl⟩
  have hcd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (L.chart i) (c.symm (c q')) :=
    ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp (c q') hcd (hmd.mdifferentiableAt_symm hzt)
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hw0
  let v : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) c q' w
  have hDv : mfderiv (𝓡 4) (𝓡 4) c.symm (c q') v = w := by
    have h := congrArg (fun A => A w) (hmd.symm_comp_deriv hq's)
    exact h
  have hv0 : v ≠ 0 := fun h0 => hw0 (by rw [← hDv, h0]; exact map_zero _)
  have hzero : mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q') v = 0 := by
    rw [hcomp, ContinuousLinearMap.comp_apply, hDv, hsq]
    exact hw
  let v' : EuclideanSpace ℝ (Fin 4) := ‖v‖⁻¹ • v
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hv'1 : ‖v'‖ = 1 := by
    simp only [v', norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnv
  have hzero' : mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q') v' = 0 := by
    have h := (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q')).map_smul ‖v‖⁻¹
      (v : TangentSpace (𝓡 4) (c q'))
    rw [hzero, smul_zero] at h
    exact h
  have hmem : ((0 : ℝ), c q', v', v') ∈
      Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
    ⟨⟨by linarith, hη.le⟩, hzK, by simp [hv'1], by simp [hv'1]⟩
  have hest := hk₀ i hi 0 le_rfl _ hmem
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hest
  beta_reduce at hest
  have hrow : rowMetricCoord (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
      (L.chart i) c (0, c q', v', v') = 0 := by
    simp [rowMetricCoord, hzero']
  have hlv : lam p₀ ≤ lam (c q', v') := hmin ⟨hzK, by simp [hv'1]⟩
  rw [hrow, zero_sub, norm_neg, Real.norm_eq_abs] at hest
  have hlam' : lam (c q', v') = limitMetricCoord L.metric c (0, c q', v', v') := rfl
  have habs := le_abs_self (limitMetricCoord L.metric c (0, c q', v', v'))
  linarith

/-- On a compact set of the limit of a row-slice presentation, the charts into the rows
eventually have injective differential. -/
theorem RowSlicePresentation.eventually_injective_mfderiv_chart
    {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ} (L : RowSlicePresentation X t)
    (S : Set L.Limit) (hS : IsCompact S) :
    ∀ᶠ i in atTop, ∀ q ∈ S, Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i) q) := by
  refine hS.induction_on (p := fun s => ∀ᶠ i in atTop, ∀ q ∈ s,
    Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i) q)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i q hq => absurd hq (notMem_empty q)
  · intro s s' hss' h
    exact h.mono fun i hi q hq => hi q (hss' hq)
  · intro s s' h h'
    filter_upwards [h, h'] with i hi hi' q hq
    exact hq.elim (hi q) (hi' q)
  · intro q _
    obtain ⟨U, hU, hev⟩ := L.eventually_injective_mfderiv_chart_nhds q
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hev⟩

/-- **Ricci flatness of the static limit of a row-slice presentation**, proved. -/
theorem rowSliceRicciFlat {k : ℕ} : RowSliceRicciFlatStatement.{u} E k := by
  intro hdim A X δ y hrows _htime t hage L z
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit := chart_mem_atlas _ z
  have hz : z ∈ c.source := mem_chart_source _ z
  have hy₀ : c z ∈ c.target := c.map_source hz
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c z) hy₀
  let K := Metric.closedBall (c z) (r / 2)
  let U := Metric.ball (c z) (r / 2)
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact K := isCompact_closedBall _ _
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : c z ∈ U := Metric.mem_ball_self (by linarith)
  have hUt : U ⊆ c.target := hUK.trans hKt
  have hsub : ({c z} : Set (EuclideanSpace ℝ (Fin 4))) ⊆ U := singleton_subset_iff.mpr hzU
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  have hKimg : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((L.exhausts _ hKimg).and (L.eventually_injective_mfderiv_chart _ hKimg))
  have hψ (i : ℕ) (hi : N ≤ i) : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) U :=
    (L.chart_smooth i).comp (hcs.mono hUt) fun w hw => (hN i hi).1 ⟨w, hUK hw, rfl⟩
  have hψinj (i : ℕ) (hi : N ≤ i) : ∀ w ∈ U,
      Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) w) := by
    intro w hw
    have hwt := hUt hw
    have hdi : c.symm w ∈ L.domain i := (hN i hi).1 ⟨w, hUK hw, rfl⟩
    have hcd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (L.chart i) (c.symm w) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp w hcd (hmd.mdifferentiableAt_symm hwt), ContinuousLinearMap.coe_comp]
    exact ((hN i hi).2 (c.symm w) ⟨w, hUK hw, rfl⟩).comp (hmd.symm.mfderiv_injective hwt)
  let bas := chartModelBasis (EuclideanSpace ℝ (Fin 4))
  -- the pulled back coefficients along the shifted rows and of the limit
  let B : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun j =>
    pullbackMetricCoefficients ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)))) (L.chart (j + N) ∘ c.symm)
  let B₀ := pullbackMetricCoefficients L.metric c.symm
  have hB (j : ℕ) : ContDiffOn ℝ ∞ (B j) U :=
    contDiffOn_pullback_metric_coefficients _ hU (hψ (j + N) (by omega))
  have hB₀ : ContDiffOn ℝ ∞ B₀ U :=
    contDiffOn_pullback_metric_coefficients _ hU (hcs.mono hUt)
  -- joint smoothness of the coordinate expressions on an open box
  let O : Set (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4)) := Ioo (-1) 1 ×ˢ (U ×ˢ univ)
  have hO : IsOpen O := isOpen_Ioo.prod (hU.prod isOpen_univ)
  let F : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) → ℝ := fun j =>
    rowMetricCoord (X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N))) (L.chart (j + N)) c
  have hF (j : ℕ) : ContDiffOn ℝ 2 (F j) O := by
    let n := L.subsequence (j + N)
    have hJ := contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo
      (hrows.Ioo_subset_regular hage n) hU (hψ (j + N) (by omega))
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2.1)) O :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2.1)) O
        (Ioo (t n - 1) (t n + 1) ×ˢ U) := by
      intro q hq
      exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact (h2.of_le ENat.LEInfty.out).congr fun q _ => rfl
  have hF₀ : ContDiffOn ℝ 2 (limitMetricCoord L.metric c) O := by
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => q.2.1) O :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h1 := (hB₀.comp hmap fun q hq => hq.2.1).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact (h2.of_le ENat.LEInfty.out).congr fun q _ => rfl
  have hconvN : MapCPConvergenceOn
      (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) 2 F
      (limitMetricCoord L.metric c) := by
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv 2 ε hε
    exact ⟨k0, fun j hj => hk0 (j + N) (by omega)⟩
  -- entrywise convergence of the Gram coefficients at `c z`
  let Λ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).prod 0)
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Λ, Prod.norm_def]
  have hentry (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      MapCPConvergenceOn {c z} 2 (fun j w => B j w (bas l) (bas m))
        (fun w => B₀ w (bas l) (bas m)) := by
    have hl : bas l ≠ 0 := bas.ne_zero l
    have hm : bas m ≠ 0 := bas.ne_zero m
    let a : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) := (0, 0, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m)
    have hΛa (w : EuclideanSpace ℝ (Fin 4)) :
        Λ w + a = (0, w, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) := by
      simp [Λ, a]
    have hunit (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
        ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hD : ∀ w ∈ ({c z} : Set (EuclideanSpace ℝ (Fin 4))), Λ w + a ∈
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) ∩ O := by
      intro w hw
      rw [mem_singleton_iff.mp hw, hΛa]
      exact ⟨⟨⟨by linarith, hη.le⟩, hUK hzU, hunit _ hl, hunit _ hm⟩,
        ⟨by norm_num, by norm_num⟩, hzU, mem_univ _⟩
    have hsl := mapCPConvergenceOn_affine_slice hO hF hF₀ Λ hΛ a hD hconvN
    have hslc (j : ℕ) : ContDiffOn ℝ 2 (fun w => F j (Λ w + a)) U :=
      (hF j).comp (Λ.contDiff.add contDiff_const).contDiffOn fun w hw => by
        rw [hΛa]
        exact ⟨⟨by norm_num, by norm_num⟩, hw, mem_univ _⟩
    have hslc₀ : ContDiffOn ℝ 2 (fun w => limitMetricCoord L.metric c (Λ w + a)) U :=
      hF₀.comp (Λ.contDiff.add contDiff_const).contDiffOn fun w hw => by
        rw [hΛa]
        exact ⟨⟨by norm_num, by norm_num⟩, hw, mem_univ _⟩
    have hsc := mapCPConvergenceOn_comp_clm hU hsub hslc hslc₀
      ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) hsl
    have e1 : (fun j w => B j w (bas l) (bas m)) = fun j w =>
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) (F j (Λ w + a)) := by
      funext j w
      rw [bilin_rescale (B j w) hl hm, hΛa]
      have hFB : F j (0, w, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) =
          B j w (‖bas l‖⁻¹ • bas l) (‖bas m‖⁻¹ • bas m) := by
        simp only [F, rowMetricCoord, add_zero]
        rfl
      rw [hFB]
      rfl
    have e2 : (fun w => B₀ w (bas l) (bas m)) = fun w =>
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ)
          (limitMetricCoord L.metric c (Λ w + a)) := by
      funext w
      rw [bilin_rescale (B₀ w) hl hm, hΛa]
      rfl
    rw [e1, e2]
    exact hsc
  -- the Gram matrices converge in `C²` at `c z`, hence their two-jets converge
  have hent (j : ℕ) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      ContDiffOn ℝ 2 (fun w => B j w (bas l) (bas m)) U :=
    (((hB j).clm_apply contDiffOn_const).clm_apply contDiffOn_const).of_le
      ENat.LEInfty.out
  have hent₀ (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      ContDiffOn ℝ 2 (fun w => B₀ w (bas l) (bas m)) U :=
    ((hB₀.clm_apply contDiffOn_const).clm_apply contDiffOn_const).of_le ENat.LEInfty.out
  have hgram : MapCPConvergenceOn {c z} 2 (fun j => coefficientGram (B j))
      (coefficientGram B₀) :=
    mapCPConvergenceOn_pi hU hsub
      (fun l => mapCPConvergenceOn_pi hU hsub (hentry l) (fun m j => hent j l m)
        (fun m => hent₀ l m))
      (fun l j => contDiffOn_pi.mpr fun m => hent j l m)
      (fun l => contDiffOn_pi.mpr fun m => hent₀ l m)
  have hjet := tendsto_jet2_of_mapCPConvergenceOn hU hsub
    (fun j => contDiffOn_coefficientGram ((hB j).of_le ENat.LEInfty.out))
    (contDiffOn_coefficientGram (hB₀.of_le ENat.LEInfty.out)) hgram (mem_singleton _)
  have hpos : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → 0 < B₀ (c z) v v := fun v hv =>
    pullbackMetricCoefficients_pos L.metric (hmd.symm.mfderiv_injective hy₀) hv
  have hdet : (Matrix.of (jet2 (coefficientGram B₀) (c z)).1).det ≠ 0 :=
    det_coefficientGram_ne_zero' hpos
  -- the Ricci jets of the rows converge to the Ricci jet of the limit
  have hlimR (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      Tendsto (fun j => jetRicci bas (jet2 (coefficientGram (B j)) (c z)) l m) atTop
        (𝓝 (jetRicci bas (jet2 (coefficientGram B₀) (c z)) l m)) :=
    ((contDiffAt_jetRicci bas hdet l m).continuousAt.tendsto).comp hjet
  -- the row Ricci tensors on the chart vectors
  let β : ℕ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun j =>
    (ricciTensor ((X (L.subsequence (j + N))).data.S.base.metric (t (L.subsequence (j + N))))
      ((L.chart (j + N) ∘ c.symm) (c z))).bilinearComp
      (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart (j + N) ∘ c.symm) (c z))
      (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart (j + N) ∘ c.symm) (c z))
  have hrowR (j : ℕ) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      β j (bas l) (bas m) = jetRicci bas (jet2 (coefficientGram (B j)) (c z)) l m :=
    ricciTensor_mfderiv_eq_jetRicci _ hU (hψ (j + N) (by omega)) (hψinj (j + N) (by omega))
      hV hzU l m
  -- the Ricci flow equation: the time derivative of the row metrics is `-2 Ric`
  have hderiv (v w : EuclideanSpace ℝ (Fin 4)) (hv : v ∈ Metric.closedBall 0 1)
      (hw : w ∈ Metric.closedBall 0 1) : Tendsto (fun j => β j v w) atTop (𝓝 0) := by
    let a : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) := (0, c z, v, w)
    let Λ' : ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) := ContinuousLinearMap.inl ℝ ℝ _
    have hΛ' : ‖Λ'‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by simp [Λ', Prod.norm_def]
    have hΛa (s : ℝ) : Λ' s + a = (s, c z, v, w) := by simp [Λ', a]
    have hD : ∀ s ∈ ({0} : Set ℝ), Λ' s + a ∈
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) ∩ O := by
      intro s hs
      rw [mem_singleton_iff.mp hs, hΛa]
      exact ⟨⟨⟨by linarith, hη.le⟩, hUK hzU, hv, hw⟩,
        ⟨by norm_num, by norm_num⟩, hzU, mem_univ _⟩
    have hsl := mapCPConvergenceOn_affine_slice hO hF hF₀ Λ' hΛ' a hD hconvN
    have hslc (j : ℕ) : ContDiffOn ℝ 2 (fun s => F j (Λ' s + a)) (Ioo (-1) 1) :=
      (hF j).comp (Λ'.contDiff.add contDiff_const).contDiffOn fun s hs => by
        rw [hΛa]
        exact ⟨hs, hzU, mem_univ _⟩
    have hslc₀ : ContDiffOn ℝ 2 (fun s => limitMetricCoord L.metric c (Λ' s + a))
        (Ioo (-1) 1) :=
      hF₀.comp (Λ'.contDiff.add contDiff_const).contDiffOn fun s hs => by
        rw [hΛa]
        exact ⟨hs, hzU, mem_univ _⟩
    have hjs := tendsto_jet2_of_mapCPConvergenceOn isOpen_Ioo
      (singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩) hslc hslc₀ hsl (mem_singleton 0)
    have h1 : Tendsto (fun j => fderiv ℝ (fun s => F j (Λ' s + a)) 0) atTop
        (𝓝 (fderiv ℝ (fun s => limitMetricCoord L.metric c (Λ' s + a)) 0)) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hjs
    have hconst : (fun s => limitMetricCoord L.metric c (Λ' s + a)) =
        fun _ => limitMetricCoord L.metric c a := by
      funext s
      rw [hΛa]
      rfl
    rw [hconst, fderiv_const_apply] at h1
    have h2 := (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp h1)
    rw [map_zero] at h2
    have hval (j : ℕ) : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (fderiv ℝ (fun s => F j (Λ' s + a)) 0) = -2 * β j v w := by
      let n := L.subsequence (j + N)
      have hfun : (fun s => F j (Λ' s + a)) = fun s =>
          ((X n).data.S.base.metric (t n + s)).inner ((L.chart (j + N) ∘ c.symm) (c z))
            (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart (j + N) ∘ c.symm) (c z) v)
            (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart (j + N) ∘ c.symm) (c z) w) := by
        funext s
        rw [hΛa]
        rfl
      have hreg : t n + 0 ∈ (X n).domain.regular := by
        rw [add_zero]
        exact hrows.Ioo_subset_regular hage n ⟨by linarith, by linarith⟩
      have hd := ((X n).hasDerivAt_inner hreg ((L.chart (j + N) ∘ c.symm) (c z))
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart (j + N) ∘ c.symm) (c z) v)
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart (j + N) ∘ c.symm) (c z) w)).comp_const_add (t n) 0
      rw [ContinuousLinearMap.apply_apply, hfun, fderiv_apply_one_eq_deriv, hd.deriv, add_zero]
      rfl
    have h3 : Tendsto (fun j => (-1 / 2 : ℝ) * (-2 * β j v w)) atTop (𝓝 ((-1 / 2) * 0)) :=
      (h2.congr hval).const_mul _
    rw [mul_zero] at h3
    refine h3.congr fun j => ?_
    ring
  -- every chart component of the limit Ricci tensor vanishes
  have hzero (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      jetRicci bas (jet2 (coefficientGram B₀) (c z)) l m = 0 := by
    have hl : bas l ≠ 0 := bas.ne_zero l
    have hm : bas m ≠ 0 := bas.ne_zero m
    have hunit (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
        ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have h0 := (hderiv _ _ (hunit _ hl) (hunit _ hm)).const_mul (‖bas l‖ * ‖bas m‖)
    rw [mul_zero] at h0
    have h0' : Tendsto (fun j => jetRicci bas (jet2 (coefficientGram (B j)) (c z)) l m)
        atTop (𝓝 0) :=
      h0.congr fun j => by rw [← hrowR j l m, bilin_rescale (β j) hl hm]
    exact tendsto_nhds_unique (hlimR l m) h0'
  have hlimeq (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      ricciTensor L.metric (c.symm (c z)) (mfderiv (𝓡 4) (𝓡 4) c.symm (c z) (bas l))
        (mfderiv (𝓡 4) (𝓡 4) c.symm (c z) (bas m)) = 0 := by
    rw [ricciTensor_mfderiv_eq_jetRicci L.metric c.open_target hcs
      (fun w hw => hmd.symm.mfderiv_injective hw) rfl hy₀ l m]
    exact hzero l m
  rw [← c.left_inv hz]
  exact metricRicciAt_eq_zero_of_basis L.metric (c.symm (c z))
    (mfderiv (𝓡 4) (𝓡 4) c.symm (c z)) (hmd.symm.mfderiv_injective hy₀) bas hlimeq

end RicciFlow.Bamler.Structure
