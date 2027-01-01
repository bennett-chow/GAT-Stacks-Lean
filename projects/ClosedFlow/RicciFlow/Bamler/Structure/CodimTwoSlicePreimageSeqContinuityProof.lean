/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimagePointCaptureProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsSliceCaptureProof
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

/-! # Sequential continuity of the slice preimages

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5815, with Bamler II, Theorem 9.31(c).
`codimTwoSlicePreimageSeqContinuity` proves `CodimTwoSlicePreimageSeqContinuityStatementGen`
(`CodimTwoSlicePreimagePointCaptureProof.lean`), with no children.

*Proof.* Let `J_k → ∞`, `x_k → x` and `θ_{J_k} x → y ∈ ℛ*_{-a}`.

* `L'.chart_j` is uniformly Lipschitz near `x`: in the chart `e` at `x`, the `C⁰` part of
  `L'.metric_converges` bounds the pulled-back metrics on a closed coordinate ball by `Λ |v|²`,
  so the image of the coordinate segment has length `≤ √Λ |e x_k - e x|`
  (`riemannianEDistOf_le_of_pullback_segment`, `exists_eventually_bilin_le_of_mapCP`).
* `D.map_j` is uniformly Lipschitz near `y` at time `-a`, in the same way from `D.slice_metric`
  in a chart ball around `y` in `ℛ*` (`LimitRowSpacetimeMapsAlong'.exists_chart_ball`); and
  `θ_{J_k} x = c(c'⁻¹ q_k, -a)` with `q_k → q₀` (open embedding of the chart).
* With `L'.chart_j x = D.map_j (θ_j x)` (the hypothesis on `θ` on the compact set
  `{x} ∪ {x_k}`), `d_j(D.map_j y, L'.chart_j x_k) → 0` along `j = J_k`.
* If `θ_{J_k} x_k` stays out of a neighbourhood `W` of `y` along a subsequence, take a further
  subsequence with `J` strictly increasing; the slice capture
  (`limitRowSpacetimeMapsSliceCapture`) writes `L'.chart_j x_k = D.map_j z'_k` with `z'_k ∈ W`
  in `U_j`, and `D.injOn` at time `-a` gives `θ_j x_k = z'_k ∈ W`, a contradiction.

Generic helpers: `riemannianEDistOf_le_of_pullback_segment` and
`exists_eventually_bilin_le_of_mapCP`. Neither fixed-time nullity nor `ℛ ⊆ ℛ*` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry DifferentialGeometry.Geometry MeasureTheory
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The image of a segment under a map with bounded pulled-back metric.** If `f` is `C¹` on an
open set containing the segment `[p, q]` and `f^* g (q - p, q - p) ≤ Λ |q - p|²` along it, then
`d_g(f p, f q) ≤ √Λ |q - p|`. -/
theorem riemannianEDistOf_le_of_pullback_segment (g : SmoothRiemannianMetric I M) {f : V → M}
    {U : Set V} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, V) I 1 f U) {p q : V}
    (hseg : segment ℝ p q ⊆ U) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hb : ∀ z ∈ segment ℝ p q,
      pullbackMetricCoefficients g f z (q - p) (q - p) ≤ Λ * ‖q - p‖ ^ 2) :
    riemannianEDistOf g (f p) (f q) ≤ ENNReal.ofReal (Real.sqrt Λ * ‖q - p‖) := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) p q
  have hη : Icc (0 : ℝ) 1 ⊆ ⇑η ⁻¹' segment ℝ p q := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact subset_rfl
  have η_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (f ∘ η) (Icc 0 1) := (hf.mono hseg).comp η_smooth hη
  have h1 := edistOf_le_metricPathELength g zero_le_one hγ
  have h0 : (f ∘ η) 0 = f p := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  have h1' : (f ∘ η) 1 = f q := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  rw [h0, h1'] at h1
  refine h1.trans ?_
  rw [metricPathELength_eq]
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (g.inner ((f ∘ η) t) (mfderiv 𝓘(ℝ, ℝ) I (f ∘ η) t 1)
        (mfderiv 𝓘(ℝ, ℝ) I (f ∘ η) t 1))) ≤ ENNReal.ofReal (Real.sqrt Λ * ‖q - p‖) := by
    intro t ht
    have hti : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hzU : η t ∈ U := hseg (hη hti)
    have hfd : MDifferentiableAt 𝓘(ℝ, V) I f (η t) :=
      ((hf (η t) hzU).contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt one_ne_zero
    have hηd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) η t :=
      mdifferentiableAt_iff_differentiableAt.2 (ContinuousAffineMap.differentiableAt _)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I (f ∘ η) t =
        (mfderiv 𝓘(ℝ, V) I f (η t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) η t) :=
      mfderiv_comp (x := t) hfd hηd
    have hη1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) η t 1 = q - p := by
      rw [mfderiv_eq_fderiv]
      exact (show q - p = fderiv ℝ (ContinuousAffineMap.lineMap (R := ℝ) p q) t 1 by
        simp).symm
    rw [hcomp, ContinuousLinearMap.comp_apply, hη1]
    have hb' := hb (η t) (hη hti)
    rw [pullbackMetricCoefficients_apply] at hb'
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_sq (norm_nonneg (q - p)), ← Real.sqrt_mul hΛ]
    exact Real.sqrt_le_sqrt hb'
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.sqrt Λ * ‖q - p‖))
    measurableSet_Ioo ?_).trans ?_
  · intro t ht
    exact hconst t ht
  · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **A uniform upper bound from `C⁰` convergence of bilinear forms.** If bilinear forms `P_k`
converge in `C⁰` on `K × B̄₁ × B̄₁` to a form `F` continuous on the compact `K`, then
`P_k(z)(v, v) ≤ Λ |v|²` on `K` for some `Λ > 0` and all large `k`. -/
theorem exists_eventually_bilin_le_of_mapCP {K : Set V} (hK : IsCompact K)
    (P : ℕ → V → V →L[ℝ] V →L[ℝ] ℝ) (Fl : V → V →L[ℝ] V →L[ℝ] ℝ) (hF : ContinuousOn Fl K)
    (h : MapCPConvergenceOn (K ×ˢ (closedBall (0 : V) 1 ×ˢ closedBall (0 : V) 1)) 0
      (fun k q => P k q.1 q.2.1 q.2.2) (fun q => Fl q.1 q.2.1 q.2.2)) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v : V, P k z v v ≤ Λ * ‖v‖ ^ 2 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF
  obtain ⟨k₀, hk₀⟩ := h 1 one_pos
  refine ⟨|B| + 1, by positivity, eventually_atTop.2 ⟨k₀, fun k hk z hz v => ?_⟩⟩
  have hunit : ∀ u : V, ‖u‖ ≤ 1 → P k z u u ≤ |B| + 1 := by
    intro u hu
    have hmem : (z, u, u) ∈ K ×ˢ (closedBall (0 : V) 1 ×ˢ closedBall (0 : V) 1) :=
      ⟨hz, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hu⟩
    have h1 := hk₀ k hk 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h2 : Fl z u u ≤ ‖Fl z‖ * ‖u‖ * ‖u‖ :=
      (Real.le_norm_self _).trans ((Fl z).le_opNorm₂ u u)
    have h3 : ‖Fl z‖ * ‖u‖ * ‖u‖ ≤ |B| := by
      have hFB : ‖Fl z‖ ≤ |B| := (hB z hz).trans (le_abs_self B)
      have hu0 := norm_nonneg u
      have hF0 := norm_nonneg (Fl z)
      calc ‖Fl z‖ * ‖u‖ * ‖u‖ ≤ ‖Fl z‖ * 1 * 1 := by gcongr
        _ ≤ |B| := by simpa using hFB
    linarith [(abs_le.1 h1).2]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hs : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨v₁, hv₁, hvv⟩ : ∃ v₁ : V, ‖v₁‖ = 1 ∧ v = ‖v‖ • v₁ :=
    ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne'], by
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
  have hP : P k z v v = ‖v‖ ^ 2 * P k z v₁ v₁ := by
    conv_lhs => rw [hvv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hP, mul_comm (|B| + 1)]
  exact mul_le_mul_of_nonneg_left (hunit v₁ hv₁.le) (by positivity)

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sequential continuity of the slice preimages**
(`CodimTwoSlicePreimageSeqContinuityStatementGen`; see the module docstring). -/
theorem codimTwoSlicePreimageSeqContinuity {n : ℕ} :
    CodimTwoSlicePreimageSeqContinuityStatementGen.{u} E n := by
  intro _ _ Y X _ _ _ _ _ _ _ φ R C hRC w M _ _ hI hIn hcompat κ _ a ha
    N _ _ _ _ _ g L' D _ θ hθ x J hJ x' hx' y₀ hy₀ hy₀t hθx
  have ha0 : -a < 0 := by linarith [ha.1]
  -- the hypothesis on `θ` on the compact set `{x} ∪ {x_k}`
  obtain ⟨K', -, -, hK't, hθK⟩ := hθ _ hx'.isCompact_insert_range
  -- a chart ball around `y₀` in `ℛ*`
  obtain ⟨c, c', hs, hc'at, hint, hdim, q₀, ρ, hρ, hball, hballS, hq₀⟩ :=
    D.exists_chart_ball hRC.2.1 hy₀ hy₀t ha0
  have hot : -a ∈ c.openTimes :=
    ⟨hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)⟩
  set z₀ := c.toSliceManifold hot hdim (c'.symm q₀)
  have hz₀ : sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z₀ = y₀ := hq₀
  have hιc : Continuous (sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E)) :=
    continuous_subtype_val.comp MetricFlow.SliceManifold.continuous_val
  have hc'm := IsManifold.subset_maximalAtlas (I := 𝓡 c.dim) (n := ∞) hc'at
  have hq₀t : q₀ ∈ c'.target := hball (mem_ball_self hρ)
  -- `D.map` is uniformly Lipschitz near `y₀` at time `-a`
  set Kc := closedBall q₀ (ρ / 2)
  have hKcb : Kc ⊆ ball q₀ ρ := closedBall_subset_ball (half_lt_self hρ)
  have hKct : Kc ⊆ c'.target := hKcb.trans hball
  have hKcc : IsCompact Kc := isCompact_closedBall _ _
  have hPc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨-a, hs⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hKcS : ∀ q ∈ Kc, c.toSpaceTime (c'.symm q, ⟨-a, hs⟩) ∈
      limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat :=
    fun q hq => hballS q (hKcb hq)
  have hcontD : ContinuousOn (pullbackMetricCoefficients (c.metric (-a)) c'.symm) Kc :=
    ((c.metric (-a)).contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp)
      c'.open_target (contMDiffOn_symm_of_mem_maximalAtlas hc'm)).continuousOn.mono hKct
  obtain ⟨ΛD, hΛD, hevD⟩ := exists_eventually_bilin_le_of_mapCP hKcc
    (fun j => pullbackMetricCoefficients
      ((X (φ (κ j))).toLimitRow.S.base.metric ((X (φ (κ j))).toLimitRow.T + -a))
      ((fun y => D.map j (c.toSpaceTime (y, ⟨-a, hs⟩))) ∘ c'.symm))
    _ hcontD (D.slice_metric c (-a) hs c' hc'at Kc hKct hKcc hKcS 0)
  have hKcimg : IsCompact ((fun q => c.toSpaceTime (c'.symm q, ⟨-a, hs⟩)) '' Kc) :=
    hKcc.image_of_continuousOn (hPc.comp_continuousOn (c'.continuousOn_symm.mono hKct))
  have hexD := D.exhausts _ hKcimg (by rintro _ ⟨q, hq, rfl⟩; exact hKcS q hq)
  have hlipD : ∀ᶠ j in atTop, ∀ q ∈ Kc,
      riemannianEDistOf
        ((X (φ (κ j))).toLimitRow.S.base.metric ((X (φ (κ j))).toLimitRow.T + -a))
        (D.map j y₀) (D.map j (c.toSpaceTime (c'.symm q, ⟨-a, hs⟩))) ≤
        ENNReal.ofReal (Real.sqrt ΛD * ‖q - q₀‖) := by
    filter_upwards [hevD, hexD] with j hjΛ hjK q hq
    set U := c'.target ∩ c'.symm ⁻¹'
      ((fun y : c.Carrier => c.toSpaceTime (y, ⟨-a, hs⟩)) ⁻¹' D.domain j)
    have hUo : IsOpen U := c'.isOpen_inter_preimage_symm ((D.domain_open j).preimage hPc)
    have hKU : Kc ⊆ U := fun q' hq' => ⟨hKct hq', hjK ⟨q', hq', rfl⟩⟩
    have hsm : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
        ((fun y => D.map j (c.toSpaceTime (y, ⟨-a, hs⟩))) ∘ c'.symm) U :=
      (D.slice_smooth c j (-a) hs).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hc'm).mono inter_subset_left) fun u hu => hu.2
    have hq₀K : q₀ ∈ Kc := mem_closedBall_self (by positivity)
    have hseg : segment ℝ q₀ q ⊆ Kc := (convex_closedBall q₀ (ρ / 2)).segment_subset hq₀K hq
    have h := riemannianEDistOf_le_of_pullback_segment _ hUo
      (hsm.of_le (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) (hseg.trans hKU) hΛD.le
      fun z hz => hjΛ z (hseg hz) (q - q₀)
    simp only [Function.comp_apply] at h
    rw [hq₀] at h
    exact h
  -- `L'.chart` is uniformly Lipschitz near `x`
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r₀, hr₀, hr₀e⟩ := Metric.isOpen_iff.1 e.open_target (e x) (mem_chart_target _ x)
  set Ke := closedBall (e x) (r₀ / 2)
  have hKet : Ke ⊆ e.target := (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀e
  have hKec : IsCompact Ke := isCompact_closedBall _ _
  have hcontL : ContinuousOn (pullbackMetricCoefficients g e.symm) Ke :=
    (g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp)
      e.open_target contMDiffOn_chart_symm).continuousOn.mono hKet
  obtain ⟨ΛL, hΛL, hevL⟩ := exists_eventually_bilin_le_of_mapCP hKec
    (fun j => pullbackMetricCoefficients
      ((X (φ (κ j))).toLimitRow.S.base.metric ((X (φ (κ j))).toLimitRow.T + -a))
      (L'.chart j ∘ e.symm))
    _ hcontL (L'.metric_converges e (chart_mem_atlas _ x) Ke hKet hKec 0)
  have hKeimg : IsCompact (e.symm '' Ke) :=
    hKec.image_of_continuousOn (e.continuousOn_symm.mono hKet)
  have hlipL : ∀ᶠ j in atTop, ∀ q ∈ Ke,
      riemannianEDistOf
        ((X (φ (κ j))).toLimitRow.S.base.metric ((X (φ (κ j))).toLimitRow.T + -a))
        (L'.chart j x) (L'.chart j (e.symm q)) ≤
        ENNReal.ofReal (Real.sqrt ΛL * ‖q - e x‖) := by
    filter_upwards [hevL, L'.exhausts _ hKeimg] with j hjΛ hjK q hq
    set U := e.target ∩ e.symm ⁻¹' L'.domain j
    have hUo : IsOpen U := e.isOpen_inter_preimage_symm (L'.domain_open j)
    have hKU : Ke ⊆ U := fun q' hq' => ⟨hKet hq', hjK ⟨q', hq', rfl⟩⟩
    have hsm : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L'.chart j ∘ e.symm) U :=
      (L'.chart_smooth j).comp (contMDiffOn_chart_symm.mono inter_subset_left)
        fun u hu => hu.2
    have hxK : e x ∈ Ke := mem_closedBall_self (by positivity)
    have hseg : segment ℝ (e x) q ⊆ Ke :=
      (convex_closedBall (e x) (r₀ / 2)).segment_subset hxK hq
    have h := riemannianEDistOf_le_of_pullback_segment _ hUo
      (hsm.of_le (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) (hseg.trans hKU) hΛL.le
      fun z hz => hjΛ z (hseg hz) (q - e x)
    simp only [Function.comp_apply] at h
    rw [e.left_inv (mem_chart_source _ x)] at h
    exact h
  -- the contradiction argument
  rw [tendsto_def]
  intro W hW
  change ∀ᶠ k in atTop, θ (J k) (x' k) ∈ W
  by_contra hbad
  obtain ⟨σ₁, hσ₁, hb₁⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hbad)
  obtain ⟨σ₂, hσ₂, hmono⟩ :=
    Filter.strictMono_subseq_of_tendsto_atTop (hJ.comp hσ₁.tendsto_atTop)
  have hσ : Tendsto (fun k => σ₁ (σ₂ k)) atTop atTop :=
    hσ₁.tendsto_atTop.comp hσ₂.tendsto_atTop
  have hκ' : StrictMono (fun k => J (σ₁ (σ₂ k))) := hmono
  have hκ't : Tendsto (fun k => J (σ₁ (σ₂ k))) atTop atTop := hκ'.tendsto_atTop
  have hθK' := hκ't.eventually hθK
  -- the row distance to `D.map y₀` tends to zero
  have hdist : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf
        ((X (φ (κ (J (σ₁ (σ₂ k)))))).toLimitRow.S.base.metric
          ((X (φ (κ (J (σ₁ (σ₂ k)))))).toLimitRow.T + -a))
        (D.map (J (σ₁ (σ₂ k))) y₀) (L'.chart (J (σ₁ (σ₂ k))) (x' (σ₁ (σ₂ k)))) <
        ENNReal.ofReal r := by
    intro r hr
    set LD := Real.sqrt ΛD + 1
    set LL := Real.sqrt ΛL + 1
    have hLD0 : 0 < LD := by positivity
    have hLL0 : 0 < LL := by positivity
    set δD := min (ρ / 2) (r / (4 * LD))
    set δL := min (r₀ / 2) (r / (4 * LL))
    have hδD0 : 0 < δD := lt_min (by positivity) (by positivity)
    have hδL0 : 0 < δL := lt_min (by positivity) (by positivity)
    -- `θ_j x` in chart coordinates near `q₀`
    set WD := c.toSpaceTime '' ((c'.source ∩ c' ⁻¹' ball q₀ δD) ×ˢ univ)
    have hWDo : IsOpen WD := c.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((c'.isOpen_inter_preimage isOpen_ball).prod isOpen_univ)
    have hyWD : y₀ ∈ WD := ⟨(c'.symm q₀, ⟨-a, hs⟩),
      ⟨⟨c'.map_target hq₀t, by rw [mem_preimage, c'.right_inv hq₀t]; exact mem_ball_self hδD0⟩,
        trivial⟩, hq₀⟩
    have hθxW : ∀ᶠ k in atTop, θ (J (σ₁ (σ₂ k))) x ∈ WD :=
      (hθx.comp hσ).eventually (hWDo.mem_nhds hyWD)
    have hxe : ∀ᶠ k in atTop,
        x' (σ₁ (σ₂ k)) ∈ e.source ∧ e (x' (σ₁ (σ₂ k))) ∈ ball (e x) δL := by
      have h1 := (hx'.comp hσ).eventually (e.open_source.mem_nhds (mem_chart_source _ x))
      have h2 : Tendsto (fun k => e (x' (σ₁ (σ₂ k)))) atTop (𝓝 (e x)) :=
        (e.continuousOn.continuousAt
          (e.open_source.mem_nhds (mem_chart_source _ x))).tendsto.comp (hx'.comp hσ)
      exact h1.and (h2.eventually (isOpen_ball.mem_nhds (mem_ball_self hδL0)))
    filter_upwards [hθK', hθxW, hxe, hκ't.eventually hlipD, hκ't.eventually hlipL] with
      k hkθ hkW hke hkD hkL
    obtain ⟨⟨p, τ⟩, ⟨hp, -⟩, hpτ⟩ := hkW
    have hxK : x ∈ insert x (range x') := mem_insert _ _
    obtain ⟨hθK'x, -, hθeq⟩ := hkθ x hxK
    have hτ : τ = ⟨-a, hs⟩ := by
      apply Subtype.ext
      have h1 := hK't _ hθK'x
      rw [← hpτ, RegularChart.toSpaceTime_time] at h1
      exact h1
    subst hτ
    have hpq : c'.symm (c' p) = p := c'.left_inv hp.1
    have hpK : c' p ∈ Kc := ball_subset_closedBall
      (ball_subset_ball (min_le_left _ _) hp.2)
    have hD1 := hkD (c' p) hpK
    rw [hpq, hpτ, ← hθeq] at hD1
    have hL1 := hkL _ (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hke.2))
    rw [e.left_inv hke.1] at hL1
    have hdD : Real.sqrt ΛD * ‖c' p - q₀‖ ≤ r / 4 := by
      have h1 : ‖c' p - q₀‖ < δD := by rw [← dist_eq_norm]; exact hp.2
      have h2 : δD ≤ r / (4 * LD) := min_le_right _ _
      have h3 : Real.sqrt ΛD * ‖c' p - q₀‖ ≤ LD * ‖c' p - q₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h4 : LD * ‖c' p - q₀‖ ≤ LD * (r / (4 * LD)) :=
        mul_le_mul_of_nonneg_left (h1.le.trans h2) hLD0.le
      have h5 : LD * (r / (4 * LD)) = r / 4 := by field_simp
      linarith
    have hdL : Real.sqrt ΛL * ‖e (x' (σ₁ (σ₂ k))) - e x‖ ≤ r / 4 := by
      have h1 : ‖e (x' (σ₁ (σ₂ k))) - e x‖ < δL := by rw [← dist_eq_norm]; exact hke.2
      have h2 : δL ≤ r / (4 * LL) := min_le_right _ _
      have h3 : Real.sqrt ΛL * ‖e (x' (σ₁ (σ₂ k))) - e x‖ ≤
          LL * ‖e (x' (σ₁ (σ₂ k))) - e x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h4 : LL * ‖e (x' (σ₁ (σ₂ k))) - e x‖ ≤ LL * (r / (4 * LL)) :=
        mul_le_mul_of_nonneg_left (h1.le.trans h2) hLL0.le
      have h5 : LL * (r / (4 * LL)) = r / 4 := by field_simp
      linarith
    calc _ ≤ _ :=
          riemannianEDistOf_triangle _ _ (D.map (J (σ₁ (σ₂ k))) (θ (J (σ₁ (σ₂ k))) x)) _
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) := by
          rw [← hθeq]
          exact add_le_add (hD1.trans (ENNReal.ofReal_le_ofReal hdD))
            (hL1.trans (ENNReal.ofReal_le_ofReal hdL))
      _ = ENNReal.ofReal (r / 4 + r / 4) := (ENNReal.ofReal_add (by positivity)
          (by positivity)).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)
  -- the slice capture
  have hz₀S : sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z₀ ∈
      limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat := by
    rw [hz₀]
    exact hy₀
  have hV : sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) ⁻¹' W ∈ 𝓝 z₀ :=
    hιc.continuousAt.preimage_mem_nhds (by rw [hz₀]; exact hW)
  have hcap := limitRowSpacetimeMapsSliceCapture (E := E) Y (fun i => (X i).toLimitRow) φ R C
    M w hI hIn hcompat κ D (-a) z₀ hz₀S (fun k => J (σ₁ (σ₂ k))) hκ'
    (fun k => L'.chart (J (σ₁ (σ₂ k))) (x' (σ₁ (σ₂ k)))) (by rw [hz₀]; exact hdist) _ hV
  obtain ⟨k, ⟨z', hz'W, hz'D, hxk⟩, hkθ⟩ := (hcap.and hθK').exists
  have hmem : x' (σ₁ (σ₂ k)) ∈ insert x (range x') := mem_insert_of_mem _ (mem_range_self _)
  obtain ⟨hK'm, hdom, heq⟩ := hkθ _ hmem
  have hinj := D.injOn _ _ hdom _ hz'D
    ((hK't _ hK'm).trans (MetricFlow.SliceManifold.time_val z').symm) (heq.symm.trans hxk)
  exact hb₁ (σ₂ k) (by rw [hinj]; exact hz'W)

end RicciFlow.Bamler.Structure
