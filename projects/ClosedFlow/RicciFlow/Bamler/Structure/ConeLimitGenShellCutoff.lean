/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellRadialMassChildren
import RicciFlow.Bamler.Structure.ConeLimitGenShellChartScalar
import RicciFlow.Bamler.Structure.ConeLimitRowCutoff

/-! # Row cutoffs with a uniform Laplacian bound, dimension `n`

Proof of `RowCutoffLaplacianStatementGen` (Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`, the Claim): the mirror of
`rowCutoffLaplacianGen` with `𝓡 4 → 𝓡 n`. The local-pullback, jet and push-forward lemmas of
`RowCutoff` are dimension generic and reused; the late-row parametrizations are
`SplitStaticLimitGen.eventually_chart_comp_symm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness

universe u uE

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure.ChartScalar

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure.ChartScalar

/-- **Row cutoffs with a uniform Laplacian bound**, proved. Around `z`, take a bump `β` in a
chart `c` of the limit supported in a small ball `B`; on late rows `chart i ∘ c.symm` is an
injective immersion on `B`, so `β` pushes forward to a smooth cutoff `φ_i`. Its Laplacian at
`chart i (c.symm w)` is `lapJet β` of the pulled back Gram field at `w`, which converges
smoothly, uniformly in the time window, to the nondegenerate limit field. -/
theorem rowCutoffLaplacianGen {n k : ℕ} : RowCutoffLaplacianStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows t hage L z U hU
  have : NeZero n := ⟨by omega⟩
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let c := chartAt (EuclideanSpace ℝ (Fin n)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ z
  have hz : z ∈ c.source := mem_chart_source _ z
  have hy₀ : c z ∈ c.target := c.map_source hz
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  -- a ball around `c z` inside the target and mapped into `U`
  have hT : IsOpen (c.target ∩ c.symm ⁻¹' interior U) :=
    c.isOpen_inter_preimage_symm isOpen_interior
  have hzT : c z ∈ c.target ∩ c.symm ⁻¹' interior U := by
    refine ⟨hy₀, ?_⟩
    rw [mem_preimage, c.left_inv hz]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hT (c z) hzT
  let K := Metric.closedBall (c z) (R / 2)
  let B := Metric.ball (c z) (R / 2)
  have hKT : K ⊆ c.target ∩ c.symm ⁻¹' interior U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKt : K ⊆ c.target := fun w hw => (hKT hw).1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hB : IsOpen B := Metric.isOpen_ball
  -- the bump
  let β : ContDiffBump (c z) := ⟨R / 8, R / 4, by positivity, by linarith⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hβs : tsupport β = Metric.closedBall (c z) (R / 4) := β.tsupport_eq
  have hβc : IsCompact (tsupport β) := by
    rw [hβs]
    exact isCompact_closedBall _ _
  have hβB : tsupport β ⊆ B := by
    rw [hβs]
    exact Metric.closedBall_subset_ball (by linarith)
  -- the time window and the late rows
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  set η₂ := min η 1 with hη₂def
  have hη₂ : 0 < η₂ := lt_min hη one_pos
  have hη₂1 : η₂ ≤ 1 := min_le_right η 1
  have hη₂η : η₂ ≤ η := min_le_left η 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (L.eventually_chart_comp_symm (E := E) hc hK hKt)
  have hψs (j : ℕ) : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (j + N) ∘ c.symm) B :=
    (hN (j + N) (by omega)).2.2.2 B hBK hB
  -- the Gram fields on `O = (-η₂, η₂) × B`
  let O : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Ioo (-η₂) η₂ ×ˢ B
  have hO : IsOpen O := isOpen_Ioo.prod hB
  let D : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc (-(η₂ / 2)) 0 ×ˢ tsupport β
  have hD : IsCompact D := isCompact_Icc.prod hβc
  have hDO : D ⊆ O := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hβB hq.2⟩
  let P : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun j q =>
    pullbackMetricCoefficients ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)) + q.1)) (L.chart (j + N) ∘ c.symm) q.2
  let P₀ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun q => pullbackMetricCoefficients L.metric c.symm q.2
  let G : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ) := fun j q =>
    coefficientGramCLM (EuclideanSpace ℝ (Fin n)) (P j q)
  let G₀ : ℝ × EuclideanSpace ℝ (Fin n) → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ) := fun q =>
    coefficientGramCLM (EuclideanSpace ℝ (Fin n)) (P₀ q)
  have hP (j : ℕ) : ContDiffOn ℝ ∞ (P j) O := by
    let j₀ := L.subsequence (j + N)
    have hJ := contDiffOn_joint_pullbackMetricCoefficients
      (X j₀).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage j₀) hB (hψs j)
    have hmap : ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (t j₀ + q.1, q.2)) O :=
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (t j₀ + q.1, q.2)) O
        (Ioo (t j₀ - 1) (t j₀ + 1) ×ˢ B) := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    exact (hJ.comp hmap hm2).congr fun q _ => rfl
  have hP₀ : ContDiffOn ℝ ∞ P₀ O :=
    (contDiffOn_pullback_metric_coefficients L.metric c.open_target hcs).comp
      contDiff_snd.contDiffOn fun q hq => hKt (hBK hq.2)
  have hG (j : ℕ) : ContDiffOn ℝ ∞ (G j) O :=
    (coefficientGramCLM (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn (hP j)
  have hG₀ : ContDiffOn ℝ ∞ G₀ O :=
    (coefficientGramCLM (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn hP₀
  have hGc : MapCInfConvergenceOnCompacts O G G₀ := by
    let bas := chartModelBasis (EuclideanSpace ℝ (Fin n))
    let Ob : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) := Ioo (-1) 1 ×ˢ (B ×ˢ univ)
    have hOb : IsOpen Ob := isOpen_Ioo.prod (hB.prod isOpen_univ)
    let F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) → ℝ := fun j =>
      rowMetricCoord (X (L.subsequence (j + N))).data.S.base.metric
        (t (L.subsequence (j + N))) (L.chart (j + N)) c
    have hF (j : ℕ) : ContDiffOn ℝ ∞ (F j) Ob := by
      let j₀ := L.subsequence (j + N)
      have hJ := contDiffOn_joint_pullbackMetricCoefficients
        (X j₀).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage j₀) hB
        (hψs j)
      have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (t j₀ + q.1, q.2.1)) Ob :=
        ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      have hm2 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (t j₀ + q.1, q.2.1)) Ob
          (Ioo (t j₀ - 1) (t j₀ + 1) ×ˢ B) := fun q hq =>
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
      have h1 := (hJ.comp hmap hm2).clm_apply
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      have h2 := h1.clm_apply
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      exact h2.congr fun q _ => rfl
    have hF₀ : ContDiffOn ℝ ∞ (limitMetricCoord L.metric c) Ob := by
      have hB₀ := contDiffOn_pullback_metric_coefficients L.metric c.open_target hcs
      have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => q.2.1) Ob :=
        (contDiff_fst.comp contDiff_snd).contDiffOn
      have h1 := (hB₀.comp hmap fun q hq => hKt (hBK hq.2.1)).clm_apply
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      have h2 := h1.clm_apply
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := Ob))
      exact h2.congr fun q _ => rfl
    let Λ : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).prod 0)
    have hΛ : ‖Λ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      simp only [Λ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_apply, Prod.norm_def, norm_zero,
        one_mul]
      rw [max_eq_left (norm_nonneg q.2)]
    have hentry (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
        MapCInfConvergenceOnCompacts O (fun j q => G j q l m) (fun q => G₀ q l m) := by
      intro K' hK' hK'O p
      have hp : (p : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hconvN : MapCPConvergenceOn
          (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p F
          (limitMetricCoord L.metric c) := by
        intro ε hε
        obtain ⟨k0, hk0⟩ := hconv p ε hε
        exact ⟨k0, fun j hj => hk0 (j + N) (by omega)⟩
      have hl : bas l ≠ 0 := bas.ne_zero l
      have hm : bas m ≠ 0 := bas.ne_zero m
      let a : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) := (0, 0, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m)
      have hΛa (q : ℝ × EuclideanSpace ℝ (Fin n)) :
          Λ q + a = (q.1, q.2, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) := by
        simp [Λ, a]
      have hunit (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
          ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hOOb : ∀ q ∈ O, Λ q + a ∈ Ob := fun q hq => by
        rw [hΛa]
        exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2, mem_univ _⟩
      have hD' : ∀ q ∈ K', Λ q + a ∈
          (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) ∩ Ob := by
        intro q hq
        have h := hK'O hq
        refine ⟨?_, hOOb q h⟩
        rw [hΛa]
        exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, hBK h.2, hunit _ hl, hunit _ hm⟩
      have hsl := mapCPConvergenceOn_affine_slice hOb (fun j => (hF j).of_le hp)
        (hF₀.of_le hp) Λ hΛ a hD' hconvN
      have hslc (j : ℕ) : ContDiffOn ℝ p (fun q => F j (Λ q + a)) O :=
        ((hF j).comp (Λ.contDiff.add contDiff_const).contDiffOn hOOb).of_le hp
      have hslc₀ : ContDiffOn ℝ p (fun q => limitMetricCoord L.metric c (Λ q + a)) O :=
        (hF₀.comp (Λ.contDiff.add contDiff_const).contDiffOn hOOb).of_le hp
      have hsc := mapCPConvergenceOn_comp_clm hO hK'O hslc hslc₀
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) hsl
      have e1 : (fun j q => G j q l m) = fun j q =>
          ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) (F j (Λ q + a)) := by
        funext j q
        rw [hΛa]
        change P j q (bas l) (bas m) = _
        rw [bilin_rescale (P j q) hl hm]
        rfl
      have e2 : (fun q => G₀ q l m) = fun q =>
          ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ)
            (limitMetricCoord L.metric c (Λ q + a)) := by
        funext q
        rw [hΛa]
        change P₀ q (bas l) (bas m) = _
        rw [bilin_rescale (P₀ q) hl hm]
        rfl
      rw [e1, e2]
      exact hsc
    have hrow (l : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
        MapCInfConvergenceOnCompacts O (fun j q m => G j q l m) (fun q m => G₀ q l m) :=
      mapCInfConvergence_pi hO (fun m => hentry l m)
        (fun m j => contDiffOn_pi.mp (contDiffOn_pi.mp (hG j) l) m)
        (fun m => contDiffOn_pi.mp (contDiffOn_pi.mp hG₀ l) m)
    exact mapCInfConvergence_pi hO hrow (fun l j => contDiffOn_pi.mp (hG j) l)
      (fun l => contDiffOn_pi.mp hG₀ l)
  have hdet : ∀ q ∈ D, (Matrix.of (G₀ q)).det ≠ 0 := by
    intro q hq
    exact det_coefficientGram_ne_zero' fun v hv => pullbackMetricCoefficients_pos L.metric
      (hmd.symm.mfderiv_injective (hKt (hBK (hβB hq.2)))) hv
  obtain ⟨C, hC⟩ := RowCutoff.exists_eventually_abs_lapJet_le hO hD hDO hG hG₀ hGc hdet hβ
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hC
  refine ⟨max C 0, η₂ / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N' + N)] with i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, by omega⟩
  obtain ⟨-, hinj, himm, -⟩ := hN (j + N) (by omega)
  obtain ⟨φ, hφ, hφψ, hφs, hφv⟩ := RowCutoff.exists_smooth_pushforward hB (hψs j)
    (hinj.mono hBK) (fun w hw => himm w (hBK hw)) hV hβ hβc hβB
  refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
  · refine hφs.trans ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨c.symm w, interior_subset (hKT (hBK (hβB hw))).2, rfl⟩
  · intro x
    rcases hφv x with h | ⟨w, -, h⟩
    · rw [h]
      norm_num
    · rw [h]
      exact β.le_one
  · have he : L.chart (j + N) z = (L.chart (j + N) ∘ c.symm) (c z) := by
      simp only [Function.comp_apply, c.left_inv hz]
    rw [he, hφψ _ (Metric.mem_ball_self (by linarith))]
    exact β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  · intro r hr x
    by_cases hx : x ∈ (L.chart (j + N) ∘ c.symm) '' tsupport β
    · obtain ⟨w, hw, rfl⟩ := hx
      have hlap := RowCutoff.laplacian_eq_lapJet
        ((X (L.subsequence (j + N))).data.S.base.metric r) hB (hψs j)
        (fun w hw => himm w (hBK hw)) hV hφ hβ hφψ (hβB hw)
      unfold sliceLaplacian
      rw [hlap]
      have hq : (r - t (L.subsequence (j + N)), w) ∈ D :=
        ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hw⟩
      have h := hN' j (by omega) _ hq
      have hr' : t (L.subsequence (j + N)) + (r - t (L.subsequence (j + N))) = r := by ring
      simp only [G, P, hr'] at h
      exact h.trans (le_max_left _ _)
    · have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hφs h)
      unfold sliceLaplacian
      rw [laplacian_congr_of_eventuallyEq _ _ (hφ x) contMDiffAt_const hev, laplacian_const]
      simp

end RicciFlow.Bamler.Structure
