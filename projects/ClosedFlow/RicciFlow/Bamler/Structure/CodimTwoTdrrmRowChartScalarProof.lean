/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowStaticProof
import RicciFlow.Bamler.Structure.ConeLimitGenShellChartScalar
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingMeanValue
import RicciFlow.Bamler.Structure.CodimTwoGoodRegionChildren
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # Scalar curvature along a slice convergence, and the chart scalar child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (line 5818).

* `SliceConvergence.tendsto_metricScalarAt` (proved): along a slice convergence `L` of rows to
  `(N, g)`, the row scalar curvatures at the chart points converge to the scalar curvature of
  `g`. The pulled back metrics converge in `C²` in a chart around `z`
  (`SliceConvergence.metric_converges`), the charts eventually have injective differential
  (`SliceConvergence.eventually_chartComparable`), and the scalar curvature is a continuous
  function of the two-jet of the coefficients (`metricScalarAt_eq_scalarJet`); this is the
  spatial form of `rowChartScalarConvergenceRowsGen`.
* `CodimTwoTdrrmSliceScalarFlatStatementGen E n` (child): the slice metric of `ℛ_{-a}` of an
  `𝔽`-limit of bad rows with tolerances tending to zero is scalar flat.
* `codimTwoTdrrmRowChartScalar_of_sliceFlat`: `CodimTwoTdrrmRowChartScalarStatementGen E n`
  over the child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair

namespace RicciFlow.Bamler.Structure

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Structure.ChartScalar

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Scalar curvature converges along a slice convergence.** -/
theorem SliceConvergence.tendsto_metricScalarAt {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g)
    (hd : d = Module.finrank ℝ E) (z : N) :
    Tendsto (fun i => metricScalarAt ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i z))
      atTop (𝓝 (metricScalarAt g z)) := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  let c := chartAt (EuclideanSpace ℝ (Fin d)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z
  have hz : z ∈ c.source := mem_chart_source _ z
  have hy₀ : c z ∈ c.target := c.map_source hz
  have hmd : c.MDifferentiable (𝓡 d) (𝓡 d) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c.symm c.target :=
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
  have hsub : ({c z} : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := singleton_subset_iff.mpr hzU
  have hconv := L.metric_converges c hc K hKt hK
  have hKimg : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp (L.eventually_chartComparable hKimg)
  have hinjC (i : ℕ) (hi : N₀ ≤ i) (x : N) (hx : x ∈ c.symm '' K) :
      Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x) := by
    intro u₁ u₂ h12
    by_contra hne
    have hpos := g.pos x (u₁ - u₂) (sub_ne_zero.mpr hne)
    have hcmp := ((hN i hi).2 x hx (u₁ - u₂)).1
    have h0 : mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i) x (u₁ - u₂) = 0 := by
      rw [map_sub, h12, sub_self]
    rw [h0] at hcmp
    simp only [map_zero, mul_zero] at hcmp
    linarith
  have hψ (i : ℕ) (hi : N₀ ≤ i) : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) U :=
    (L.chart_smooth i).comp (hcs.mono hUt) fun w hw => (hN i hi).1 ⟨w, hUK hw, rfl⟩
  have hψinj (i : ℕ) (hi : N₀ ≤ i) : ∀ w ∈ U,
      Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i ∘ c.symm) w) := by
    intro w hw
    have hwt := hUt hw
    have hdi : c.symm w ∈ L.domain i := (hN i hi).1 ⟨w, hUK hw, rfl⟩
    have hcd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (L.chart i) (c.symm w) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp w hcd (hmd.mdifferentiableAt_symm hwt), ContinuousLinearMap.coe_comp]
    exact (hinjC i hi (c.symm w) ⟨w, hUK hw, rfl⟩).comp (hmd.symm.mfderiv_injective hwt)
  let bas := chartModelBasis (EuclideanSpace ℝ (Fin d))
  -- the pulled back coefficients along the rows and of the limit
  let B : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j =>
    pullbackMetricCoefficients ((X (φ (j + N₀))).S.base.metric ((X (φ (j + N₀))).T + t))
      (L.chart (j + N₀) ∘ c.symm)
  let B₀ := pullbackMetricCoefficients g c.symm
  have hB (j : ℕ) : ContDiffOn ℝ ∞ (B j) U :=
    contDiffOn_pullback_metric_coefficients _ hU (hψ (j + N₀) (by omega))
  have hB₀ : ContDiffOn ℝ ∞ B₀ U :=
    contDiffOn_pullback_metric_coefficients _ hU (hcs.mono hUt)
  -- the coordinate expressions on an open set
  let O : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) := U ×ˢ univ
  have hO : IsOpen O := hU.prod isOpen_univ
  let F : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun j =>
    rowSliceMetricCoord ((X (φ (j + N₀))).S.base.metric ((X (φ (j + N₀))).T + t))
      (L.chart (j + N₀)) c
  have hFB (j : ℕ) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) : F j q = B j q.1 q.2.1 q.2.2 := rfl
  have hF₀B (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) : sliceMetricCoord g c q = B₀ q.1 q.2.1 q.2.2 := rfl
  have hcoord {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hb : ContDiffOn ℝ ∞ b U) :
      ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) => b q.1 q.2.1 q.2.2) O := by
    have h1 := (hb.comp contDiff_fst.contDiffOn (fun q hq => hq.1)).clm_apply
      ((contDiff_fst.comp contDiff_snd).contDiffOn (s := O))
    have h2 := h1.clm_apply ((contDiff_snd.comp contDiff_snd).contDiffOn (s := O))
    exact (h2.of_le ENat.LEInfty.out).congr fun q _ => rfl
  have hF (j : ℕ) : ContDiffOn ℝ 2 (F j) O := (hcoord (hB j)).congr fun q _ => hFB j q
  have hF₀ : ContDiffOn ℝ 2 (sliceMetricCoord g c) O := (hcoord hB₀).congr fun q _ => hF₀B q
  have hconvN : MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) 2 F (sliceMetricCoord g c) := by
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv 2 ε hε
    exact ⟨k0, fun j hj => hk0 (j + N₀) (by omega)⟩
  -- entrywise convergence of the Gram coefficients at `c z`
  let Λ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Λ, Prod.norm_def]
  have hentry (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      MapCPConvergenceOn {c z} 2 (fun j w => B j w (bas l) (bas m))
        (fun w => B₀ w (bas l) (bas m)) := by
    have hl : bas l ≠ 0 := bas.ne_zero l
    have hm : bas m ≠ 0 := bas.ne_zero m
    let a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) := (0, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m)
    have hΛa (w : EuclideanSpace ℝ (Fin d)) :
        Λ w + a = (w, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) := by
      simp [Λ, a]
    have hunit (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) :
        ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hD : ∀ w ∈ ({c z} : Set (EuclideanSpace ℝ (Fin d))), Λ w + a ∈
        (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) ∩ O := by
      intro w hw
      rw [mem_singleton_iff.mp hw, hΛa]
      exact ⟨⟨hUK hzU, hunit _ hl, hunit _ hm⟩, hzU, mem_univ _⟩
    have hsl := mapCPConvergenceOn_affine_slice hO hF hF₀ Λ hΛ a hD hconvN
    have hslc (j : ℕ) : ContDiffOn ℝ 2 (fun w => F j (Λ w + a)) U :=
      (hF j).comp (Λ.contDiff.add contDiff_const).contDiffOn fun w hw => by
        rw [hΛa]
        exact ⟨hw, mem_univ _⟩
    have hslc₀ : ContDiffOn ℝ 2 (fun w => sliceMetricCoord g c (Λ w + a)) U :=
      hF₀.comp (Λ.contDiff.add contDiff_const).contDiffOn fun w hw => by
        rw [hΛa]
        exact ⟨hw, mem_univ _⟩
    have hsc := mapCPConvergenceOn_comp_clm hU hsub hslc hslc₀
      ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) hsl
    have e1 : (fun j w => B j w (bas l) (bas m)) = fun j w =>
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) (F j (Λ w + a)) := by
      funext j w
      rw [bilin_rescale (B j w) hl hm, hΛa, hFB]
      rfl
    have e2 : (fun w => B₀ w (bas l) (bas m)) = fun w =>
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ)
          (sliceMetricCoord g c (Λ w + a)) := by
      funext w
      rw [bilin_rescale (B₀ w) hl hm, hΛa, hF₀B]
      rfl
    rw [e1, e2]
    exact hsc
  -- the Gram matrices converge in `C²` at `c z`, hence their two-jets converge
  have hent (j : ℕ) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      ContDiffOn ℝ 2 (fun w => B j w (bas l) (bas m)) U :=
    (((hB j).clm_apply contDiffOn_const).clm_apply contDiffOn_const).of_le
      ENat.LEInfty.out
  have hent₀ (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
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
  have hpos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < B₀ (c z) v v := fun v hv =>
    pullbackMetricCoefficients_pos g (hmd.symm.mfderiv_injective hy₀) hv
  have hdet : (Matrix.of (jet2 (coefficientGram B₀) (c z)).1).det ≠ 0 :=
    det_coefficientGram_ne_zero' hpos
  have hlim := ((contDiffAt_scalarJet hdet).continuousAt.tendsto).comp hjet
  -- naturality of the scalar curvature in the parametrizations
  have hrow (j : ℕ) : metricScalarAt ((X (φ (j + N₀))).S.base.metric ((X (φ (j + N₀))).T + t))
      (L.chart (j + N₀) z) =
      scalarJet (EuclideanSpace ℝ (Fin d)) (jet2 (coefficientGram (B j)) (c z)) := by
    have h := metricScalarAt_eq_scalarJet ((X (φ (j + N₀))).S.base.metric
      ((X (φ (j + N₀))).T + t)) hU (hψ (j + N₀) (by omega)) (hψinj (j + N₀) (by omega))
      hV hzU
    rw [Function.comp_apply, c.left_inv hz] at h
    exact h
  have hlimeq : metricScalarAt g z =
      scalarJet (EuclideanSpace ℝ (Fin d)) (jet2 (coefficientGram B₀) (c z)) := by
    have h := metricScalarAt_eq_scalarJet g c.open_target hcs
      (fun w hw => hmd.symm.mfderiv_injective hw) rfl hy₀
    rw [c.left_inv hz] at h
    exact h
  refine (tendsto_add_atTop_iff_nat N₀).mp ?_
  rw [hlimeq]
  exact hlim.congr fun j => (hrow j).symm

variable (E) in
/-- **Child (the slice `ℛ_{-a}` is scalar flat).** Along an `𝔽`-limit of bad rows with
tolerances tending to zero, for `a ∈ (1, 2)`, the slice metric of the regular part at time
`-a` has vanishing scalar curvature.

Why true. The regular part of the limit is Ricci flat below the top
(`Thm_limit_from_strong_splitting`, lines 5896–5897; `CodimTwoLimitRegularFlatGen`, which
gives `RegularScalarZeroBelowTop R` in every regular chart), and the slice metric is, near each
point, the pull back of a regular chart metric at time `-a` by an isometric chart
(`MetricFlow.SliceManifold`), so its scalar curvature is that of the chart metric. -/
def CodimTwoTdrrmSliceScalarFlatStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
        metricScalarAt (MetricFlow.SliceManifold.metric R.flow (-a) n) z = 0

/-- **The chart scalar child over the scalar flatness of the slice.** -/
theorem codimTwoTdrrmRowChartScalar_of_sliceFlat {n : ℕ}
    (hflat : CodimTwoTdrrmSliceScalarFlatStatementGen.{u} E n) :
    CodimTwoTdrrmRowChartScalarStatementGen.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha σ hσ L z
  have h := L.tendsto_metricScalarAt hdim.symm z
  rwa [hflat hdim Y X htol φ R C hRC a ha z] at h

/-- **Propagation of staticity to the chart points, over the scalar flatness of the slice.** -/
theorem codimTwoTdrrmRowStatic_of_sliceFlat {n : ℕ}
    (hflat : CodimTwoTdrrmSliceScalarFlatStatementGen.{u} E n) :
    CodimTwoTdrrmRowStaticStatementGen.{u} E n :=
  codimTwoTdrrmRowStatic_of_chartScalar (codimTwoTdrrmRowChartScalar_of_sliceFlat hflat)

/-- **The slice `ℛ_{-a}` is scalar flat, over the flatness of the regular part**
(`CodimTwoLimitRegularFlatGen`): every point of the slice manifold is a slice point
`ι_φ(p)` of a regular chart `φ` at time `-a`, the slice map is a local isometry from the
chart metric (`localPullMetric_sliceMetric`), and the scalar curvature is natural under
local isometries (`metricScalarAt_localPull`). -/
theorem codimTwoTdrrmSliceScalarFlat_of_limitRegularFlat {n : ℕ}
    (hF : CodimTwoLimitRegularFlatGen.{u} E n) :
    CodimTwoTdrrmSliceScalarFlatStatementGen.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha z
  have hflat := hF hdim Y X htol φ R C hRC
  obtain ⟨c, ⟨ht, hn⟩, p, rfl⟩ := z.exists_eq_toSliceManifold
  rw [← metricScalarAt_localPull (MetricFlow.SliceManifold.metric R.flow (-a) n)
    (c.toSliceManifold ht hn) (c.isLocalDiffeomorph_toSliceManifold ht hn) p,
    c.localPullMetric_sliceMetric ht hn]
  exact hflat c (-a) ht.1 (by linarith [ha.1]) p

/-- **Propagation of staticity to the chart points, over the flatness of the regular part.** -/
theorem codimTwoTdrrmRowStatic_of_limitRegularFlat {n : ℕ}
    (hF : CodimTwoLimitRegularFlatGen.{u} E n) :
    CodimTwoTdrrmRowStaticStatementGen.{u} E n :=
  codimTwoTdrrmRowStatic_of_sliceFlat (codimTwoTdrrmSliceScalarFlat_of_limitRegularFlat hF)

end RicciFlow.Bamler.Structure
