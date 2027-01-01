/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenAlmostCone
import RicciFlow.Bamler.Structure.ConeLimitConeOrientation

/-! # Charts of a static split limit in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). The dimension-`n` copies of
`SplitStaticLimit.injOn_chart`, `SplitStaticLimit.eventually_injective_mfderiv_chart_nhds`,
`splitStaticChartImmersion` and `SplitStaticLimit.eventually_chart_comp_symm`
(`ConeLimitConeOrientation`, `ConeLimitRowCutoff`) for `SplitStaticLimitGen`: on a compact
set of a chart of the limit, the late charts into the rows are injective immersions. The
proofs are those of the four-dimensional statements with `𝓡 4` replaced by `𝓡 n`; the only
use of the dimension is a unit vector of `ℝ^n`, so `n ≠ 0` is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _

/-- The chart of a static split limit is injective on its domain. -/
theorem SplitStaticLimitGen.injOn_chart {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (i : ℕ) : InjOn (L.chart i) (L.domain i) := by
  intro a ha b hb hab
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have h := (L.chart_embedding i).injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
  exact congrArg Subtype.val h

/-- Near every point of a static split limit the charts into the rows eventually have
injective differential: in a chart, the pulled back row metrics converge uniformly to the
limit metric, which is bounded below on unit vectors. -/
theorem SplitStaticLimitGen.eventually_injective_mfderiv_chart_nhds {n k : ℕ} [NeZero n]
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t) (q : L.Limit) :
    ∃ U ∈ 𝓝 q, ∀ᶠ i in atTop, ∀ q' ∈ U,
      Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i) q') := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) q
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ q
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hq : q ∈ c.source := mem_chart_source _ q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c q) (c.map_source hq)
  let K := Metric.closedBall (c q) (r / 2)
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  have hb := L.metric.contDiffOn_pullback_inner (r := 0) (s := ∞) zero_le
    (by rw [zero_add]; exact ENat.LEInfty.out) c.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc))
  let lam : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => limitMetricCoord L.metric c (0, p.1, p.2, p.2)
  have hlam : ContinuousOn lam (K ×ˢ Metric.sphere 0 1) := by
    have h1 := (hb.continuousOn.mono hKt).comp
      (continuousOn_fst (s := K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (fun p hp => (mem_prod.mp hp).1)
    exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  have hpos : ∀ p ∈ K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < lam p := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    have hv0 : v ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv
      exact zero_ne_one hv
    have hD : mfderiv (𝓡 n) (𝓡 n) c.symm z v ≠ 0 := fun h0 =>
      hv0 (hmd.symm.mfderiv_injective (hKt hz) (h0.trans (map_zero _).symm))
    exact L.metric.pos _ _ hD
  have hne : (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨(c q, EuclideanSpace.single (0 : Fin n) 1), Metric.mem_closedBall_self (by linarith),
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
  have hcd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (L.chart i) (c.symm (c q')) :=
    ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp (c q') hcd (hmd.mdifferentiableAt_symm hzt)
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hw0
  let v : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) c q' w
  have hDv : mfderiv (𝓡 n) (𝓡 n) c.symm (c q') v = w := by
    have h := congrArg (fun A => A w) (hmd.symm_comp_deriv hq's)
    exact h
  have hv0 : v ≠ 0 := fun h0 => hw0 (by rw [← hDv, h0]; exact map_zero _)
  have hzero : mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q') v = 0 := by
    rw [hcomp, ContinuousLinearMap.comp_apply, hDv, hsq]
    exact hw
  let v' : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hv'1 : ‖v'‖ = 1 := by
    simp only [v', norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnv
  have hzero' : mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q') v' = 0 := by
    have h := (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q')).map_smul ‖v‖⁻¹
      (v : TangentSpace (𝓡 n) (c q'))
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

/-- On a compact set of a static split limit, the charts into the rows eventually have
injective differential. -/
theorem SplitStaticLimitGen.eventually_injective_mfderiv_chart {n k : ℕ} [NeZero n]
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t) (S : Set L.Limit) (hS : IsCompact S) :
    ∀ᶠ i in atTop, ∀ q ∈ S, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i) q) := by
  refine hS.induction_on (p := fun s => ∀ᶠ i in atTop, ∀ q ∈ s,
    Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i) q)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i q hq => absurd hq (notMem_empty q)
  · intro s s' hss' h
    exact h.mono fun i hi q hq => hi q (hss' hq)
  · intro s s' h h'
    filter_upwards [h, h'] with i hi hi' q hq
    exact hq.elim (hi q) (hi' q)
  · intro q _
    obtain ⟨U, hU, hev⟩ := L.eventually_injective_mfderiv_chart_nhds q
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hev⟩

/-- **Local parametrizations of the rows by a limit chart.** For a chart `c` of a static
split limit and a compact `K ⊆ c.target`, on late rows `chart i ∘ c.symm` is smooth and
injective with injective differential on every open `B ⊆ K`, and `c.symm '' K` lies in the
chart domain. -/
theorem SplitStaticLimitGen.eventually_chart_comp_symm {n k : ℕ} [NeZero n]
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKt : K ⊆ c.target) :
    ∀ᶠ i in atTop, c.symm '' K ⊆ L.domain i ∧ InjOn (L.chart i ∘ c.symm) K ∧
      (∀ w ∈ K, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i ∘ c.symm) w)) ∧
      ∀ B ⊆ K, IsOpen B → ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) B := by
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hKimg : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  filter_upwards [L.exhausts _ hKimg, L.eventually_injective_mfderiv_chart _ hKimg] with i hdom himm
  refine ⟨hdom, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 := L.injOn_chart i (hdom ⟨a, ha, rfl⟩) (hdom ⟨b, hb, rfl⟩) hab
    exact c.symm.injOn (hKt ha) (hKt hb) h1
  · intro w hw
    have hwt := hKt hw
    have hdi : c.symm w ∈ L.domain i := hdom ⟨w, hw, rfl⟩
    have hcd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (L.chart i) (c.symm w) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp w hcd (hmd.mdifferentiableAt_symm hwt), ContinuousLinearMap.coe_comp]
    exact (himm (c.symm w) ⟨w, hw, rfl⟩).comp (hmd.symm.mfderiv_injective hwt)
  · intro B hBK _
    exact (L.chart_smooth i).comp (hcs.mono (hBK.trans hKt)) fun w hw => hdom ⟨w, hBK hw, rfl⟩

end RicciFlow.Bamler.Structure
