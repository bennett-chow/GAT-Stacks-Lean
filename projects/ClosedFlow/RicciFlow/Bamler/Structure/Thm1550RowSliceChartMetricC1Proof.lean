/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLocalChildren

/-! # Theorem 15.50 (iv): `C¹` extraction of the row coordinate metrics, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`thm1550RowSliceChartMetricC1` proves `Thm1550RowSliceChartMetricC1Statement E`
(`Thm1550RowSliceChartLocalChildren.lean`).

* `rsclC1_tendstoUniformlyOn` (generic): if `F_k → F₀` in `C¹` on `K × B̄ × B̄`, with `F_k`
  (eventually) and `F₀` differentiable at the points `(z, v, w)`, `z ∈ K`, then the
  derivatives of the slices `z ↦ F(z, e_a, e_b)` converge uniformly on `K`: the derivative of
  a slice is the derivative of `F` on `(e_m, 0, 0)`, and the difference of the derivatives is
  the derivative of the difference, bounded by `‖D(F_k - F₀)‖`.
* `rsclC1_coord_contDiffOn`: the coordinate expression `(z, v, w) ↦ g(dχ v, dχ w)` of a pulled
  back metric is smooth on `U × ℝᵈ × ℝᵈ` where `χ` is smooth on the open `U`.
* `rsclC1_exists_slice_read_smooth`: `ψ_k ∘ c'⁻¹` is smooth, for large `k`, on one open
  `O ⊇ K` (`D.exhausts`, `D.domain_mono`, `D.slice_smooth`).
* the assembly: `D.slice_metric` at `p = 1` along `ξ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The generic slice derivative convergence -/

/-- **`C¹` convergence passes to the derivatives of the coordinate slices.** -/
theorem rsclC1_tendstoUniformlyOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {F : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ}
    {F₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hcv : MapCPConvergenceOn (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 1 F F₀)
    (hF : ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w, DifferentiableAt ℝ (F k) (z, v, w))
    (hF₀ : ∀ z ∈ K, ∀ v w, DifferentiableAt ℝ F₀ (z, v, w)) :
    TendstoUniformlyOn (fun k => rsclDG (fun z a b => F k (z, rsclE a, rsclE b)))
      (rsclDG (fun z a b => F₀ (z, rsclE a, rsclE b))) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k0, hk0⟩ := hcv (ε / 2) (half_pos hε)
  filter_upwards [hF, eventually_ge_atTop k0] with k hk hkk z hz
  refine (dist_pi_lt_iff hε).2 fun m => (dist_pi_lt_iff hε).2 fun a =>
    (dist_pi_lt_iff hε).2 fun b => ?_
  have he : ∀ n : Fin d, rsclE n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun n => by simp [rsclE]
  set p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (z, rsclE a, rsclE b) with hp
  have hι : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin d) => (z', rsclE a, rsclE b))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z)
  have hdk := hk z hz (rsclE a) (rsclE b)
  have hd0 := hF₀ z hz (rsclE a) (rsclE b)
  have h1 : fderiv ℝ (fun z' => F k (z', rsclE a, rsclE b)) z =
      (fderiv ℝ (F k) p).comp (ContinuousLinearMap.inl ℝ _ _) :=
    (hdk.hasFDerivAt.comp z hι).fderiv
  have h0 : fderiv ℝ (fun z' => F₀ (z', rsclE a, rsclE b)) z =
      (fderiv ℝ F₀ p).comp (ContinuousLinearMap.inl ℝ _ _) :=
    (hd0.hasFDerivAt.comp z hι).fderiv
  have hsub : fderiv ℝ (fun y => F k y - F₀ y) p = fderiv ℝ (F k) p - fderiv ℝ F₀ p :=
    fderiv_sub hdk hd0
  have hb := hk0 k hkk 1 le_rfl p ⟨hz, he a, he b⟩
  rw [mapDerivNorm, norm_iteratedFDeriv_one, hsub] at hb
  have hinl : ‖(ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (rsclE m)‖ ≤ 1 := by
    rw [ContinuousLinearMap.inl_apply]
    refine norm_prod_le_iff.2 ⟨by simp [rsclE], by simp⟩
  rw [dist_comm, Real.dist_eq]
  simp only [rsclDG]
  rw [h1, h0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← sub_apply, ← Real.norm_eq_abs]
  calc ‖(fderiv ℝ (F k) p - fderiv ℝ F₀ p) ((ContinuousLinearMap.inl ℝ _ _) (rsclE m))‖
      ≤ ‖fderiv ℝ (F k) p - fderiv ℝ F₀ p‖ *
          ‖(ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (rsclE m)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε / 2 * 1 := mul_le_mul hb hinl (norm_nonneg _) (by positivity)
    _ < ε := by linarith

/-! ## Smoothness of the coordinate metrics -/

section Coord

variable {d : ℕ}

/-- The coordinate expression of a pulled back metric is smooth where the map is smooth. -/
theorem rsclC1_coord_contDiffOn {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] (gM : SmoothRiemannianMetric IM M)
    {χ : EuclideanSpace ℝ (Fin d) → M} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hχ : ContMDiffOn (𝓡 d) IM ∞ χ U) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) =>
      gM.inner (χ q.1) (mfderiv (𝓡 d) IM χ q.1 q.2.1) (mfderiv (𝓡 d) IM χ q.1 q.2.2))
      (U ×ˢ univ) := by
  have hP := contDiffOn_pullback_metric_coefficients gM hU hχ
  have h1 := hP.comp contDiffOn_fst (fun q (hq : q ∈ U ×ˢ
    (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) => hq.1)
  have h2 := h1.clm_apply (contDiff_fst.comp contDiff_snd).contDiffOn
  have h3 := h2.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn
  exact h3.congr fun q _ => rfl

/-- Differentiability at the points `(z, v, w)`, `z ∈ U`, from smoothness on `U × ℝᵈ × ℝᵈ`. -/
theorem rsclC1_differentiableAt_of_contDiffOn
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) (v w : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ F (z, v, w) :=
  (hF.differentiableOn (by simp)).differentiableAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)

end Coord

/-! ## Eventual smoothness of the slice reads -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth slice reads of the glued maps near a compact set** (as
`LimitRowSpacetimeMapsAlong'.exists_slice_read_smooth`, for `LimitRowSpacetimeMaps`). -/
theorem rsclC1_exists_slice_read_smooth [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (c : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ c.times)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact K) (hKt : K ⊆ c'.target)
    (hKd : ∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∃ O : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen O ∧ K ⊆ O ∧ O ⊆ c'.target ∧
      ∀ᶠ k in atTop, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
        ((fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm) O := by
  set x : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩) with hxdef
  have hxc : ContinuousOn x c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  have hLc : IsCompact (x '' K) := hK.image_of_continuousOn (hxc.mono hKt)
  have hLs : x '' K ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKd z hz
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (D.exhausts _ hLc hLs)
  refine ⟨c'.target ∩ x ⁻¹' D.domain k₀,
    hxc.isOpen_inter_preimage c'.open_target (D.domain_open k₀),
    fun z hz => ⟨hKt hz, hk₀ k₀ le_rfl ⟨z, hz, rfl⟩⟩, inter_subset_left, ?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk
  refine (D.slice_smooth c k s hs).comp ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas hc')).mono inter_subset_left) ?_
  intro z hz
  exact D.domain_mono hk hz.2

/-! ## The assembly -/

/-- **Row child (extraction, `C¹` of the metric), proved.** -/
theorem thm1550RowSliceChartMetricC1 : Thm1550RowSliceChartMetricC1Statement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat D ξ hξ c s hs hstar c' hc' K hKt hK
  have hcv := (D.slice_metric c s hs c' hc' K hKt hK (fun z _ => hstar _) 1).comp_subseq hξ
  obtain ⟨O, hO, hKO, hOt, hev⟩ :=
    rsclC1_exists_slice_read_smooth D c hs hc' hK hKt (fun z _ => hstar _)
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hF₀ := rsclC1_coord_contDiffOn (c.metric s) c'.open_target hcs
  refine rsclC1_tendstoUniformlyOn hcv ?_ fun z hz v w =>
    rsclC1_differentiableAt_of_contDiffOn c'.open_target hF₀ (hKt hz) v w
  filter_upwards [hξ.tendsto_atTop.eventually hev] with k hk z hz v w
  exact rsclC1_differentiableAt_of_contDiffOn hO
    (rsclC1_coord_contDiffOn ((Z (φ (ξ k))).S.base.metric ((Z (φ (ξ k))).T + s)) hO hk)
    (hKO hz) v w

end RicciFlow.Bamler.Structure
