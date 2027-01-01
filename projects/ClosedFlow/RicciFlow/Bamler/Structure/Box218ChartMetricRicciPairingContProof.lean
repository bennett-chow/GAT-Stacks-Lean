/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartDefectLowerSemicontSplit
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Box 2.18, children (Ls-2c), (Ls-2a): joint continuity of the chart metric and Ricci pairings

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), proof via
Theorem 15.69 (l.5581), second paragraph (l.5607–5614).

Proved here:

* `box218ChartMetricPairingCont : Box218ChartMetricPairingContStatement` (Ls-2c).
  `g_t(p)(T_p a, T_p b)` is the bilinear map `inCoordinates` of the metric section in the
  trivialization at `p₀`, applied to `a, b` (`inCoordinates_metric_apply`); the metric section is
  continuous at `(s, p₀)` (`LocallySmoothOn.contMDiffOn`), hence so is its coordinate
  representation (`continuousAt_hom_bundle`).
* `box218ChartRicciPairingCont : Box218ChartRicciPairingContStatement` (Ls-2a).
  The Ricci flow equation `∂_t g = -2 Ric` reads `Ric_{g_t}(eᵢ, eⱼ) = -½ ∂_t G_{ij}` for the Gram
  matrix `G` of `g_t` in the chart frame `eᵢ` at `p₀` (`chartGramMatrix`). `G` is jointly smooth
  in `(t, y)` on (chart times) × (chart target) (`chartGramMatrix_joint_contMDiffOn`), so its
  Fréchet derivative, and with it `∂_t G`, is jointly continuous. Bilinearity in the chart frame
  then gives `(p, t) ↦ Ric_{g_t}(p)(T_p a, T_p b)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In the trivialization at `p₀`, the coordinate representation of `g_p` evaluated on `u, w` is
`g_p(T_p u, T_p w)`, `T_p = tangentCoordChange I p₀ p p`. -/
theorem inCoordinates_metric_apply (g : SmoothRiemannianMetric I M) {p₀ p : M}
    (hp : p ∈ (chartAt H p₀).source) (u w : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun y : M => TangentSpace I y →L[ℝ] ℝ) p₀ p p₀ p (g.inner p) u w =
      g.inner p (tangentCoordChange I p₀ p p u) (tangentCoordChange I p₀ p p w) := by
  have hb : p ∈ (trivializationAt E (TangentSpace I) p₀).baseSet := by simpa using hp
  have hyR : p ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p₀).baseSet := Set.mem_univ p
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (x₀ := p₀) (x := p) (ϕ := g.inner p) (v := u) (w := w) hb hb hyR]
  rw [(trivializationAt ℝ (Bundle.Trivial M ℝ) p₀).coe_linearMapAt_of_mem hyR]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hb u, ← Trivialization.symmL_apply (R := ℝ) _ hb w,
    TangentBundle.symmL_trivializationAt_eq_core hp]
  rfl

/-- **Joint continuity of the metric pairing in the chart at `p₀`.** For a metric family whose
section is jointly smooth on `J × M`, `J` a neighbourhood of `s`, the pairing
`g_{τ x}(P x)(T a(x), T b(x))` is continuous at `x₀` when `τ, P, a, b` are, `τ x₀ = s`,
`P x₀ = p₀`. -/
theorem continuousAt_inner_tangentCoordChange {X : Type*} [TopologicalSpace X]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {s : ℝ} (hJ : J ∈ 𝓝 s)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (p₀ : M) {τ : X → ℝ} {P : X → M} {a b : X → E} {x₀ : X}
    (hτ : ContinuousAt τ x₀) (hP : ContinuousAt P x₀) (hτ0 : τ x₀ = s) (hP0 : P x₀ = p₀)
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀) :
    ContinuousAt (fun x => (g (τ x)).inner (P x) (tangentCoordChange I p₀ (P x) (P x) (a x))
      (tangentCoordChange I p₀ (P x) (P x) (b x))) x₀ := by
  have hc : ContinuousAt (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (s, p₀) :=
    ((hg (s, p₀) ⟨mem_of_mem_nhds hJ, mem_univ _⟩).contMDiffAt
      (prod_mem_nhds hJ univ_mem)).continuousAt
  have hF := ((continuousAt_hom_bundle (RingHom.id ℝ) _).1 hc).2
  have hx : ContinuousAt (fun x => (τ x, P x)) x₀ := hτ.prodMk hP
  have hF' := ((hF.comp_of_eq hx (by rw [hτ0, hP0])).clm_apply ha).clm_apply hb
  refine hF'.congr ?_
  have hsrc : (chartAt H p₀).source ∈ 𝓝 (P x₀) := hP0 ▸ chart_source_mem_nhds H p₀
  filter_upwards [hP hsrc] with x hx
  exact inCoordinates_metric_apply (g (τ x)) hx (a x) (b x)

end Generic

/-! ## (Ls-2c) -/

/-- **(Ls-2c) `Box218ChartMetricPairingContStatement`**: on a regular chart, the metric pairing
`(p, t) ↦ g_t(p)(T_p a, T_p b)` in the chart at `p₀` is continuous at `(p₀, s)`. -/
theorem box218ChartMetricPairingCont : Box218ChartMetricPairingContStatement := by
  intro n _ Y₀ τ₀ Tinf L φ _ s p₀ a b ha hb
  obtain ⟨c, d, hscd, hcdN, hcdT⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (box218ChartTimes_mem_nhds L φ s)
  have hcd : c ≤ d := hscd.1.trans hscd.2
  have hgs : RicciFlow.Geometry.Metric.Family.LocallySmoothOn φ.metric (Icc c d) :=
    φ.isRicciFlowOn.locallySmooth c (hcdT ⟨le_rfl, hcd⟩) d (hcdT ⟨hcd, le_rfl⟩) hcd
  exact continuousAt_inner_tangentCoordChange φ.metric hcdN hgs.contMDiffOn p₀
    (τ := fun x : φ.Carrier × φ.times => (x.2 : ℝ)) (P := Prod.fst)
    (continuous_subtype_val.comp continuous_snd).continuousAt continuousAt_fst rfl rfl ha hb

/-! ## (Ls-2a) -/

section Ricci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The chart frame vector of the chart at `p₀` is the coordinate change of the model basis
vector. -/
theorem chartBasisVecFiber_eq_tangentCoordChange {p₀ p : M} (hp : p ∈ (chartAt H p₀).source)
    (i : Fin (Module.finrank ℝ E)) :
    chartBasisVecFiber (I := I) p₀ i p = tangentCoordChange I p₀ p p (chartModelBasis E i) := by
  rw [chartBasisVecFiber, TangentBundle.symmL_trivializationAt_eq_core hp]
  rfl

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- A bilinear form on the model space, precomposed with a linear map, expanded in the model
basis. -/
theorem clm_bilin_comp_eq_sum_chartModelBasis (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E)
    (u w : E) :
    B (T u) (T w) = ∑ j, (chartModelBasis E).coord j w * ∑ i, (chartModelBasis E).coord i u *
      B (T (chartModelBasis E i)) (T (chartModelBasis E j)) := by
  conv_lhs => rw [← (chartModelBasis E).sum_repr u, ← (chartModelBasis E).sum_repr w]
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
    Module.Basis.coord_apply]

omit [I.Boundaryless] [T2Space M] in
/-- A bilinear form on `T_p M`, evaluated on `T_p u, T_p w`, expanded in the chart frame at `p₀`
with the coordinates of `u, w` in the model basis. -/
theorem clm_tangentCoordChange_eq_sum_chartBasisVecFiber {p₀ p : M}
    (hp : p ∈ (chartAt H p₀).source) (B : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (u w : E) :
    B (tangentCoordChange I p₀ p p u) (tangentCoordChange I p₀ p p w) =
      ∑ j, (chartModelBasis E).coord j w * ∑ i, (chartModelBasis E).coord i u *
        B (chartBasisVecFiber (I := I) p₀ i p) (chartBasisVecFiber (I := I) p₀ j p) := by
  simp only [chartBasisVecFiber_eq_tangentCoordChange hp]
  exact clm_bilin_comp_eq_sum_chartModelBasis B _ u w

/-- **The Ricci entries in the chart frame at `p₀` are jointly continuous along a Ricci flow.**
By `∂_t g = -2 Ric`, `Ric_{g_t}(eᵢ, eⱼ) = -½ ∂_t G_{ij}(t, y)` for the Gram matrix `G` of `g_t` in
the chart frame, read on the chart target; `G` is jointly smooth, so `∂_t G` is jointly
continuous. -/
theorem continuousAt_ricci_chartBasisVecFiber (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : IsRicciFlowOn g J) {s : ℝ} (hJ : J ∈ 𝓝 s) (p₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousAt (fun q : ℝ × M => ricciTensor (g q.1) q.2 (chartBasisVecFiber (I := I) p₀ i q.2)
      (chartBasisVecFiber (I := I) p₀ j q.2)) (s, p₀) := by
  obtain ⟨c, d, hscd, hcdN, hcdT⟩ := exists_Icc_mem_subset_of_mem_nhds hJ
  have hcd : c ≤ d := hscd.1.trans hscd.2
  have hgs : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc c d) :=
    hg.locallySmooth c (hcdT ⟨le_rfl, hcd⟩) d (hcdT ⟨hcd, le_rfl⟩) hcd
  have hsI : s ∈ Ioo c d := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.2 hcdN
  -- the Gram entry in the chart at `p₀`, read on `ℝ × E`
  set G : ℝ × E → ℝ := fun z =>
    chartGramMatrix (I := I) (g z.1) p₀ ((extChartAt I p₀).symm z.2) i j with hG
  have hGc : ContDiffOn ℝ ∞ G (Icc c d ×ˢ (extChartAt I p₀).target) := by
    have hgram := chartGramMatrix_joint_contMDiffOn g (Icc c d) hgs.contMDiffOn p₀ i j
    have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × E => (z.1, (extChartAt I p₀).symm z.2))
        (Icc c d ×ˢ (extChartAt I p₀).target) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm p₀).comp contMDiffOn_snd
        (fun z hz => hz.2))
    have hh := hgram.comp harg (fun z hz =>
      ⟨hz.1, extChartAt_symm_mem_trivializationAt_baseSet p₀ hz.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  set U : Set (ℝ × E) := Ioo c d ×ˢ (extChartAt I p₀).target with hU
  have hUo : IsOpen U := isOpen_Ioo.prod (isOpen_extChartAt_target p₀)
  have hGU : ContDiffOn ℝ ∞ G U := hGc.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hdG : ContinuousOn (fun z => fderiv ℝ G z) U :=
    hGU.continuousOn_fderiv_of_isOpen hUo (by simp)
  -- the time derivative of `G` is `-2` times the Ricci entry
  have hder : ∀ z ∈ U, ricciTensor (g z.1) ((extChartAt I p₀).symm z.2)
      (chartBasisVecFiber (I := I) p₀ i ((extChartAt I p₀).symm z.2))
      (chartBasisVecFiber (I := I) p₀ j ((extChartAt I p₀).symm z.2)) =
      -(1 / 2) * fderiv ℝ G z ((1 : ℝ), (0 : E)) := by
    intro z hz
    have hdiff : DifferentiableAt ℝ G z :=
      (hGU.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun r : ℝ => (r, z.2)) ((1 : ℝ), (0 : E)) z.1 :=
      (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
    have hFz : HasFDerivAt G (fderiv ℝ G z) (z.1, z.2) := hdiff.hasFDerivAt
    have h0 : HasDerivAt (G ∘ fun r : ℝ => (r, z.2)) (fderiv ℝ G z ((1 : ℝ), (0 : E))) z.1 :=
      HasFDerivAt.comp_hasDerivAt (l := G) (f := fun r : ℝ => (r, z.2)) z.1 hFz hpath
    have h1 : HasDerivAt (fun r => (g r).inner ((extChartAt I p₀).symm z.2)
        (chartBasisVecFiber (I := I) p₀ i ((extChartAt I p₀).symm z.2))
        (chartBasisVecFiber (I := I) p₀ j ((extChartAt I p₀).symm z.2)))
        (fderiv ℝ G z ((1 : ℝ), (0 : E))) z.1 := h0
    have hzJ : z.1 ∈ interior J := interior_mono hcdT (by rw [interior_Icc]; exact hz.1)
    have h2 := hg.hasDerivAt hzJ ((extChartAt I p₀).symm z.2)
      (chartBasisVecFiber (I := I) p₀ i ((extChartAt I p₀).symm z.2))
      (chartBasisVecFiber (I := I) p₀ j ((extChartAt I p₀).symm z.2))
    have h3 := h1.unique h2
    linarith
  have hz0 : (s, extChartAt I p₀ p₀) ∈ U := ⟨hsI, mem_extChartAt_target p₀⟩
  have hD : ContinuousAt (fun z => fderiv ℝ G z) (s, extChartAt I p₀ p₀) :=
    hdG.continuousAt (hUo.mem_nhds hz0)
  have hmap : ContinuousAt (fun q : ℝ × M => (q.1, extChartAt I p₀ q.2)) (s, p₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := extChartAt I p₀) (f := Prod.snd)
      (x := ((s, p₀) : ℝ × M)) (continuousAt_extChartAt p₀) continuousAt_snd)
  have hcont : ContinuousAt (fun q : ℝ × M =>
      -(1 / 2) * fderiv ℝ G (q.1, extChartAt I p₀ q.2) ((1 : ℝ), (0 : E))) (s, p₀) :=
    continuousAt_const.mul ((ContinuousAt.comp (g := fun z => fderiv ℝ G z)
      (f := fun q : ℝ × M => (q.1, extChartAt I p₀ q.2)) (x := ((s, p₀) : ℝ × M)) hD hmap).clm_apply
        continuousAt_const)
  refine hcont.congr ?_
  have hnhds : Ioo c d ×ˢ (chartAt H p₀).source ∈ 𝓝 (s, p₀) :=
    prod_mem_nhds (isOpen_Ioo.mem_nhds hsI) (chart_source_mem_nhds H p₀)
  filter_upwards [hnhds] with q hq
  have hqs : q.2 ∈ (extChartAt I p₀).source := by rw [extChartAt_source]; exact hq.2
  have h := hder (q.1, extChartAt I p₀ q.2) ⟨hq.1, (extChartAt I p₀).map_source hqs⟩
  dsimp only at h
  rw [(extChartAt I p₀).left_inv hqs] at h
  exact h.symm

end Ricci

/-- The Ricci entries of a regular chart in the chart frame at `p₀` are jointly continuous at
`(p₀, s)`. -/
theorem box218ChartRicciEntryCont {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time)
    (s : φ.times) (p₀ : φ.Carrier)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) :
    ContinuousAt (fun x : φ.Carrier × φ.times =>
      ricciTensor (φ.metric x.2) x.1 (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ i x.1)
        (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ j x.1)) (p₀, s) := by
  have h := continuousAt_ricci_chartBasisVecFiber φ.metric φ.isRicciFlowOn
    (box218ChartTimes_mem_nhds L φ s) p₀ i j
  have hm : ContinuousAt (fun x : φ.Carrier × φ.times => ((x.2 : ℝ), x.1)) (p₀, s) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.prodMk continuousAt_fst
  exact ContinuousAt.comp (g := fun q : ℝ × φ.Carrier => ricciTensor (φ.metric q.1) q.2
      (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ i q.2) (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ j q.2))
    (f := fun x : φ.Carrier × φ.times => ((x.2 : ℝ), x.1)) (x := (p₀, s)) h hm

/-- **(Ls-2a) `Box218ChartRicciPairingContStatement`**: on a regular chart, the Ricci pairing
`(p, t) ↦ Ric_{g_t}(p)(T_p a, T_p b)` in the chart at `p₀` is continuous at `(p₀, s)`. It is
`∑ᵢⱼ aⁱ bʲ Ric_{g_t}(eᵢ, eⱼ)` in the chart frame `eᵢ` at `p₀`, and each entry is continuous
(`continuousAt_ricci_chartBasisVecFiber`). -/
theorem box218ChartRicciPairingCont : Box218ChartRicciPairingContStatement := by
  intro n _ Y₀ τ₀ Tinf L φ _ s p₀ a b ha hb
  have hent : ∀ i j, ContinuousAt (fun x : φ.Carrier × φ.times =>
      ricciTensor (φ.metric x.2) x.1 (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ i x.1)
        (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ j x.1)) (p₀, s) := fun i j =>
    box218ChartRicciEntryCont L φ s p₀ i j
  have hco : ∀ (c : φ.Carrier × φ.times → EuclideanSpace ℝ (Fin φ.dim)),
      ContinuousAt c (p₀, s) → ∀ i, ContinuousAt (fun x =>
        (chartModelBasis (EuclideanSpace ℝ (Fin φ.dim))).coord i (c x)) (p₀, s) := fun c hc i =>
    (LinearMap.continuous_of_finiteDimensional
      ((chartModelBasis (EuclideanSpace ℝ (Fin φ.dim))).coord i)).continuousAt.comp hc
  have hcont : ContinuousAt (fun x : φ.Carrier × φ.times =>
      ∑ j, (chartModelBasis (EuclideanSpace ℝ (Fin φ.dim))).coord j (b x) *
        ∑ i, (chartModelBasis (EuclideanSpace ℝ (Fin φ.dim))).coord i (a x) *
          ricciTensor (φ.metric x.2) x.1 (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ i x.1)
            (chartBasisVecFiber (I := 𝓡 φ.dim) p₀ j x.1)) (p₀, s) :=
    tendsto_finsetSum _ fun j _ => (hco b hb j).mul
      (tendsto_finsetSum _ fun i _ => (hco a ha i).mul (hent i j))
  refine hcont.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (chart_source_mem_nhds (EuclideanSpace ℝ (Fin φ.dim)) p₀)] with x hx
  have hx' : x.1 ∈ (chartAt (EuclideanSpace ℝ (Fin φ.dim)) p₀).source := hx
  exact (clm_tangentCoordChange_eq_sum_chartBasisVecFiber hx' (ricciTensor (φ.metric x.2) x.1)
    (a x) (b x)).symm

end RicciFlow.Bamler.Structure
