/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellStaticPropagation
import RicciFlow.Bamler.Structure.ConeLimitGenRadialCharts
import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! # Scalar convergence at the chart images of split static rows, dimension `n`

Proof of `RowChartScalarConvergenceRowsStatementGen` (Bamler III, arXiv:2009.03243v2,
proof of `Thm_limit_from_almost_cone`, the Claim): the mirror of `rowChartScalarConvergenceRowsGen`
with `𝓡 4 → 𝓡 n`; the jet and slice lemmas of `ChartScalar` are dimension generic and reused.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Structure.ChartScalar

universe u uE

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-- **Scalar convergence at chart images along split static rows**, proved. -/
theorem rowChartScalarConvergenceRowsGen {n k : ℕ} :
    RowChartScalarConvergenceRowsStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows t hage L z
  have : NeZero n := ⟨by omega⟩
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  let c := chartAt (EuclideanSpace ℝ (Fin n)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ z
  have hz : z ∈ c.source := mem_chart_source _ z
  have hy₀ : c z ∈ c.target := c.map_source hz
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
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
  have hsub : ({c z} : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := singleton_subset_iff.mpr hzU
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  have hKimg : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((L.exhausts _ hKimg).and (L.eventually_injective_mfderiv_chart _ hKimg))
  have hψ (i : ℕ) (hi : N ≤ i) : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) U :=
    (L.chart_smooth i).comp (hcs.mono hUt) fun w hw => (hN i hi).1 ⟨w, hUK hw, rfl⟩
  have hψinj (i : ℕ) (hi : N ≤ i) : ∀ w ∈ U,
      Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i ∘ c.symm) w) := by
    intro w hw
    have hwt := hUt hw
    have hdi : c.symm w ∈ L.domain i := (hN i hi).1 ⟨w, hUK hw, rfl⟩
    have hcd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (L.chart i) (c.symm w) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp w hcd (hmd.mdifferentiableAt_symm hwt), ContinuousLinearMap.coe_comp]
    exact ((hN i hi).2 (c.symm w) ⟨w, hUK hw, rfl⟩).comp (hmd.symm.mfderiv_injective hwt)
  let bas := chartModelBasis (EuclideanSpace ℝ (Fin n))
  -- the pulled back coefficients along the shifted rows and of the limit
  let B : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun j =>
    pullbackMetricCoefficients ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)))) (L.chart (j + N) ∘ c.symm)
  let B₀ := pullbackMetricCoefficients L.metric c.symm
  have hB (j : ℕ) : ContDiffOn ℝ ∞ (B j) U :=
    contDiffOn_pullback_metric_coefficients _ hU (hψ (j + N) (by omega))
  have hB₀ : ContDiffOn ℝ ∞ B₀ U :=
    contDiffOn_pullback_metric_coefficients _ hU (hcs.mono hUt)
  -- joint smoothness of the coordinate expressions on an open box
  let O : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) := Ioo (-1) 1 ×ˢ (U ×ˢ univ)
  have hO : IsOpen O := isOpen_Ioo.prod (hU.prod isOpen_univ)
  let F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ := fun j =>
    rowMetricCoord (X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N))) (L.chart (j + N)) c
  have hF (j : ℕ) : ContDiffOn ℝ 2 (F j) O := by
    let j₀ := L.subsequence (j + N)
    have hJ := contDiffOn_joint_pullbackMetricCoefficients
      (X j₀).data.isSolution.smoothMetric isOpen_Ioo
      (hrows.Ioo_subset_regular hage j₀) hU (hψ (j + N) (by omega))
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (t j₀ + q.1, q.2.1)) O :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (t j₀ + q.1, q.2.1)) O
        (Ioo (t j₀ - 1) (t j₀ + 1) ×ˢ U) := by
      intro q hq
      exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact (h2.of_le ENat.LEInfty.out).congr fun q _ => rfl
  have hF₀ : ContDiffOn ℝ 2 (limitMetricCoord L.metric c) O := by
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => q.2.1) O :=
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
  let Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0)
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Λ, Prod.norm_def]
  have hentry (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      MapCPConvergenceOn {c z} 2 (fun j w => B j w (bas l) (bas m))
        (fun w => B₀ w (bas l) (bas m)) := by
    have hl : bas l ≠ 0 := bas.ne_zero l
    have hm : bas m ≠ 0 := bas.ne_zero m
    let a : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) := (0, 0, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m)
    have hΛa (w : EuclideanSpace ℝ (Fin n)) :
        Λ w + a = (0, w, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) := by
      simp [Λ, a]
    have hunit (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
        ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hD : ∀ w ∈ ({c z} : Set (EuclideanSpace ℝ (Fin n))), Λ w + a ∈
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
  have hent (j : ℕ) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      ContDiffOn ℝ 2 (fun w => B j w (bas l) (bas m)) U :=
    (((hB j).clm_apply contDiffOn_const).clm_apply contDiffOn_const).of_le
      ENat.LEInfty.out
  have hent₀ (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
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
  have hpos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < B₀ (c z) v v := fun v hv =>
    pullbackMetricCoefficients_pos L.metric (hmd.symm.mfderiv_injective hy₀) hv
  have hdet : (Matrix.of (jet2 (coefficientGram B₀) (c z)).1).det ≠ 0 :=
    det_coefficientGram_ne_zero' hpos
  have hlim := ((contDiffAt_scalarJet hdet).continuousAt.tendsto).comp hjet
  -- naturality of the scalar curvature in the parametrizations
  have hrow (j : ℕ) : metricScalarAt ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)))) (L.chart (j + N) z) =
      scalarJet (EuclideanSpace ℝ (Fin n)) (jet2 (coefficientGram (B j)) (c z)) := by
    have h := metricScalarAt_eq_scalarJet ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)))) hU (hψ (j + N) (by omega)) (hψinj (j + N) (by omega))
      hV hzU
    rw [Function.comp_apply, c.left_inv hz] at h
    exact h
  have hlimeq : metricScalarAt L.metric z =
      scalarJet (EuclideanSpace ℝ (Fin n)) (jet2 (coefficientGram B₀) (c z)) := by
    have h := metricScalarAt_eq_scalarJet L.metric c.open_target hcs
      (fun w hw => hmd.symm.mfderiv_injective hw) rfl hy₀
    rw [c.left_inv hz] at h
    exact h
  refine (tendsto_add_atTop_iff_nat N).mp ?_
  rw [hlimeq]
  exact hlim.congr fun j => (hrow j).symm

end RicciFlow.Bamler.Structure
