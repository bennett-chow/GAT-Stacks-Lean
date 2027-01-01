/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGram
import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing

/-! # Gram convergence through the slice charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331): the coordinates converge in `C^∞_loc`, so
their gradients converge locally uniformly.

We prove `SliceGramChartConvergenceStatement` (the chart child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplittingGram`).

Proof. Let `c` be the chart of `N` at `z₀`, `w₀ = c z₀`, and `K` a closed ball around `w₀`
in `c.target`. Write `Aᵢ(w) = d(chartᵢ ∘ c.symm)(w)`, `Gᵢ(w) = Aᵢ(w)^* gᵢ` (the pulled back
row metric, a bilinear map) and `Yᵢ = yᵢ ∘ chartᵢ ∘ c.symm`. For an inner product `h` on
`W`, a surjection `A : V → W` with `A^* h` invertible, and gradients `∇f` of covectors
`ℓ_f`, one has `h(∇a, ∇b) = (ℓ_a ∘ A)((A^* h)^{-1}(ℓ_b ∘ A))` (`gram_eq_gramOfForm`).
Eventually `Gᵢ(w)` is invertible near `w₀`, since it converges to the invertible chart
coefficient `G∞(w₀)` of `g`; this makes `Aᵢ(w)` injective, hence bijective (`d = dim E`).
So the row Gram entry at `chartᵢ (c.symm w)` is `Φ(Gᵢ(w), dYᵢ_a(w), dYᵢ_b(w))` with
`Φ(G, ℓ, ℓ') = ℓ(G^{-1} ℓ')`, continuous at invertible `G`. The `C⁰` convergence of the
metric coefficients (in operator norm, from the unit balls), the `C¹` convergence of the
coordinates and the continuity of the limits give convergence of the arguments of `Φ` as
`(i, w) → (∞, w₀)`, to those of the limit Gram entry at `z₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Analysis helpers -/

/-- Uniform convergence on a neighbourhood and continuity of the limit give convergence
along `atTop ×ˢ 𝓝 x₀`. -/
theorem tendsto_prod_of_eventually_dist_le {α β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace β] {F : ℕ → α → β} {f : α → β} {K : Set α} {x₀ : α} (hK : K ∈ 𝓝 x₀)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, dist (F n x) (f x) ≤ ε)
    (hc : ContinuousAt f x₀) :
    Tendsto (fun p : ℕ × α => F p.1 p.2) (atTop ×ˢ 𝓝 x₀) (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hu (ε / 3) (by positivity)
  have h2 : ∀ᶠ x in 𝓝 x₀, x ∈ K ∧ dist (f x) (f x₀) < ε / 3 :=
    (eventually_mem_set.mpr hK).and (Metric.tendsto_nhds.mp hc _ (by positivity))
  filter_upwards [h1.prod_mk h2] with p hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have h4 := hp1 p.2 hp2
  calc dist (F p.1 p.2) (f x₀) ≤ dist (F p.1 p.2) (f p.2) + dist (f p.2) (f x₀) :=
        dist_triangle _ _ _
    _ < ε := by linarith

/-- A bilinear form bounded by `ε` on the unit balls has norm at most `ε`. -/
theorem norm_bilin_le_of_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u v : V, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |B u v| ≤ ε) : ‖B‖ ≤ ε :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hε fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hε fun v hv => by
      simpa [Real.norm_eq_abs] using h u v hu.le hv.le

/-- An injective bilinear form on a finite-dimensional space is invertible. -/
theorem exists_equiv_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (G : V →L[ℝ] V →L[ℝ] ℝ) (hG : Function.Injective G) :
    G ∈ range ((↑) : (V ≃L[ℝ] (V →L[ℝ] ℝ)) → V →L[ℝ] V →L[ℝ] ℝ) := by
  have hfr : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hs : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := (G : V →ₗ[ℝ] V →L[ℝ] ℝ))).mp hG
  refine ⟨(LinearEquiv.ofBijective (G : V →ₗ[ℝ] V →L[ℝ] ℝ) ⟨hG, hs⟩).toContinuousLinearEquiv,
    ?_⟩
  ext u
  rfl

/-- The dual Gram entry `ℓ(G^{-1} ℓ')` of two covectors for a bilinear form `G`. -/
def gramOfForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : V →L[ℝ] V →L[ℝ] ℝ) (l l' : V →L[ℝ] ℝ) : ℝ :=
  l (G.inverse l')

/-- The dual Gram entry is continuous at an invertible form. -/
theorem continuousAt_gramOfForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (e : V ≃L[ℝ] (V →L[ℝ] ℝ)) (l l' : V →L[ℝ] ℝ) :
    ContinuousAt (fun q : (V →L[ℝ] V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) =>
      gramOfForm q.1 q.2.1 q.2.2) ((e : V →L[ℝ] V →L[ℝ] ℝ), l, l') := by
  have hinv : ContinuousAt (fun q : (V →L[ℝ] V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) =>
      q.1.inverse) ((e : V →L[ℝ] V →L[ℝ] ℝ), l, l') :=
    ContinuousAt.comp (x := ((e : V →L[ℝ] V →L[ℝ] ℝ), l, l'))
      (g := ContinuousLinearMap.inverse) (f := Prod.fst)
      (contDiffAt_map_inverse (n := 0) e).continuousAt continuous_fst.continuousAt
  exact (continuous_snd.fst.continuousAt).clm_apply
    (hinv.clm_apply continuous_snd.snd.continuousAt)

/-- **Gram entries of gradients through a surjection.** If `A : V → W` is linear with
invertible pulled back form `A^* h`, and `ga, gb` represent `la, lb` for `h`, then
`h(ga, gb) = (la ∘ A)((A^* h)^{-1}(lb ∘ A))`. -/
theorem gram_eq_gramOfForm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hfr : Module.finrank ℝ V = Module.finrank ℝ W)
    (h : W →L[ℝ] W →L[ℝ] ℝ) (A : V →L[ℝ] W) {ga gb : W} {la lb : W →L[ℝ] ℝ}
    (hga : ∀ v, h ga v = la v) (hgb : ∀ v, h gb v = lb v)
    (hG : h.bilinearComp A A ∈ range ((↑) : (V ≃L[ℝ] (V →L[ℝ] ℝ)) → V →L[ℝ] V →L[ℝ] ℝ)) :
    h ga gb = gramOfForm (h.bilinearComp A A) (la.comp A) (lb.comp A) := by
  obtain ⟨e, he⟩ := hG
  have hinj : Function.Injective A := by
    intro u₁ u₂ h12
    apply e.injective
    have : (e : V →L[ℝ] V →L[ℝ] ℝ) u₁ = (e : V →L[ℝ] V →L[ℝ] ℝ) u₂ := by
      rw [he]
      ext v
      simp [ContinuousLinearMap.bilinearComp_apply, h12]
    exact this
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := (A : V →ₗ[ℝ] W))).mp hinj
  obtain ⟨u, hu⟩ := hsurj gb
  have heu : (e : V →L[ℝ] V →L[ℝ] ℝ) u = lb.comp A := by
    rw [he]
    ext v
    simp [ContinuousLinearMap.bilinearComp_apply, hu, hgb]
  rw [gramOfForm, ← he, ContinuousLinearMap.inverse_equiv, ← heu]
  simp [hu, hga]

/-- `HasFDerivAt.fderiv` on a Euclidean space. -/
theorem fderiv_eq_of_hasFDerivAt_euclid {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] F} {x : EuclideanSpace ℝ (Fin d)}
    (h : HasFDerivAt f f' x) : fderiv ℝ f x = f' :=
  h.fderiv

/-! ## The chart child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The pulled back row metric in a chart, as a bilinear map. -/
def rowPullbackForm {d : ℕ} {N : Type*} [TopologicalSpace N] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (Ψ : N → M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (h.inner (Ψ (c.symm w)) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
    (mfderiv (𝓡 d) 𝓘(ℝ, E) (Ψ ∘ c.symm) w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) (Ψ ∘ c.symm) w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)

/-- **Gram convergence through the charts.** -/
theorem sliceGramChartConvergence (k : ℕ) : SliceGramChartConvergenceStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L ψ hψ yinf hyinf a b z₀ ε hε
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hc
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z₀
  set w₀ : EuclideanSpace ℝ (Fin d) := c z₀ with hw₀def
  have hw₀ : w₀ ∈ c.target := c.map_source (mem_chart_source _ z₀)
  have hw₀' : w₀ ∈ (extChartAt (𝓡 d) z₀).target := mem_extChartAt_target z₀
  have hx0 : (extChartAt (𝓡 d) z₀).symm w₀ = z₀ := extChartAt_to_inv z₀
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp c.open_target w₀ hw₀
  set K := Metric.closedBall w₀ (r / 2) with hK
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrt
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKn : K ∈ 𝓝 w₀ := Metric.closedBall_mem_nhds _ (half_pos hr)
  have hψt := hψ.tendsto_atTop
  have hdom : ∀ᶠ i in atTop, c.symm '' K ⊆ L.domain (ψ i) :=
    hψt.eventually (L.exhausts _ (hKc.image_of_continuousOn (c.continuousOn_symm.mono hKt)))
  have hband := (hφ.comp hψ).tendsto_atTop.eventually (LimitRow.eventually_mem_band hlim ht)
  have hrow : ∀ᶠ i in atTop, ∀ j : Fin k,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (φ (ψ i)) j ((X (φ (ψ i))).T + t)) := by
    filter_upwards [hband] with i hi j
    exact splitting_component_contMDiff ((hy (φ (ψ i))).smooth j) hi
  -- smoothness of the chart compositions on `K`
  have hgood : ∀ᶠ i in atTop, ∀ w ∈ K,
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart (ψ i) ∘ c.symm) w := by
    filter_upwards [hdom] with i hdi w hw
    have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c.symm w :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hKt hw))
    have h2 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart (ψ i)) (c.symm w) :=
      (L.chart_smooth (ψ i)).contMDiffAt ((L.domain_open (ψ i)).mem_nhds (hdi ⟨w, hw, rfl⟩))
    exact h2.comp w h1
  -- the coordinate derivatives of the rows
  have hfd : ∀ᶠ i in atTop, ∀ j : Fin k, ∀ w ∈ K,
      HasFDerivAt (fun w => y (φ (ψ i)) j ((X (φ (ψ i))).T + t) (L.chart (ψ i) (c.symm w)))
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y (φ (ψ i)) j ((X (φ (ψ i))).T + t))
          (L.chart (ψ i) (c.symm w)) : E →L[ℝ] ℝ).comp
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart (ψ i) ∘ c.symm) w :
            EuclideanSpace ℝ (Fin d) →L[ℝ] E)) w := by
    filter_upwards [hrow, hgood] with i hi hgi j w hw
    exact hasMFDerivAt_iff_hasFDerivAt.mp
      (((hi j).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp w
        ((hgi w hw).mdifferentiableAt (by simp)).hasMFDerivAt)
  -- the limit coordinates
  have hYinf : ∀ j : Fin k, ContDiffOn ℝ ∞ (fun w => yinf j (c.symm w)) c.target := fun j =>
    contMDiffOn_iff_contDiffOn.mp ((hyinf.1 j).comp_contMDiffOn contMDiffOn_chart_symm)
  -- S1: the pulled back metrics
  have hGu : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i in atTop, ∀ w ∈ K,
      dist (rowPullbackForm ((X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t))
        (L.chart (ψ i)) c w) (chartCoeff g z₀ w) ≤ ε' := by
    intro ε' hε'
    obtain ⟨k0, hk0⟩ := (L.metric_converges c hcA K hKt hKc 0) ε' hε'
    filter_upwards [hψt.eventually_ge_atTop k0] with i hi w hw
    rw [dist_eq_norm]
    refine norm_bilin_le_of_unit _ hε'.le fun u v hu hv => ?_
    have h := hk0 (ψ i) hi 0 le_rfl (w, u, v)
      ⟨hw, mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hv⟩
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  have hCc : ContinuousAt (chartCoeff g z₀) w₀ :=
    ((contDiffOn_chartCoeff g (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
      z₀).continuousOn).continuousAt
      ((isOpen_extChartAt_target z₀).mem_nhds hw₀')
  have hG : Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      rowPullbackForm ((X (φ (ψ p.1))).S.base.metric ((X (φ (ψ p.1))).T + t))
        (L.chart (ψ p.1)) c p.2) (atTop ×ˢ 𝓝 w₀) (𝓝 (chartCoeff g z₀ w₀)) :=
    tendsto_prod_of_eventually_dist_le (F := fun i w =>
      rowPullbackForm ((X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t))
        (L.chart (ψ i)) c w) hKn hGu hCc
  -- S2: the coordinate differentials
  have hdY : ∀ j : Fin k, Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun w => y (φ (ψ p.1)) j ((X (φ (ψ p.1))).T + t)
        (L.chart (ψ p.1) (c.symm w))) p.2)
      (atTop ×ˢ 𝓝 w₀) (𝓝 (fderiv ℝ (fun w => yinf j (c.symm w)) w₀)) := by
    intro j
    refine tendsto_prod_of_eventually_dist_le (F := fun i => fderiv ℝ (fun w =>
      y (φ (ψ i)) j ((X (φ (ψ i))).T + t) (L.chart (ψ i) (c.symm w)))) hKn ?_ ?_
    · intro ε' hε'
      obtain ⟨k0, hk0⟩ := hyinf.2 j c hcA K hKc hKt 1 ε' hε'
      filter_upwards [hfd, eventually_ge_atTop k0] with i hi hik w hw
      have hd1 := (hi j w hw).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun w => yinf j (c.symm w)) w :=
        ((hYinf j).contDiffAt (c.open_target.mem_nhds (hKt hw))).differentiableAt (by simp)
      have h := hk0 i hik 1 le_rfl w hw
      rw [mapDerivNorm, norm_iteratedFDeriv_one] at h
      beta_reduce at h
      rw [fderiv_fun_sub hd1 hd2] at h
      rw [dist_eq_norm]
      exact h
    · exact ((hYinf j).continuousOn_fderiv_of_isOpen c.open_target (by simp)).continuousAt
        (c.open_target.mem_nhds hw₀)
  -- S3: the limit form is invertible
  have hCinj : Function.Injective (chartCoeff g z₀ w₀) := by
    intro u₁ u₂ h12
    by_contra hne
    have h := chartCoeff_pos g z₀ hw₀' (sub_ne_zero.mpr hne)
    have h0 : chartCoeff g z₀ w₀ (u₁ - u₂) = 0 := by rw [map_sub, h12, sub_self]
    rw [h0] at h
    simp at h
  obtain ⟨eL, heL⟩ := exists_equiv_of_injective _ hCinj
  -- S4: the limit Gram entry through the chart
  have hlimit : g.inner z₀ (gradientFun g (yinf a) z₀) (gradientFun g (yinf b) z₀) =
      gramOfForm (chartCoeff g z₀ w₀) (fderiv ℝ (fun w => yinf a (c.symm w)) w₀)
        (fderiv ℝ (fun w => yinf b (c.symm w)) w₀) := by
    have hD (j : Fin k) : fderiv ℝ (fun w => yinf j (c.symm w)) w₀ =
        (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yinf j) ((extChartAt (𝓡 d) z₀).symm w₀) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) (extChartAt (𝓡 d) z₀).symm w₀ :
            EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fderiv_eq_of_hasFDerivAt_euclid (hasMFDerivAt_iff_hasFDerivAt.mp
        (((hyinf.1 j).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp w₀
          ((mdifferentiableOn_extChartAt_symm (I := 𝓡 d) (x := z₀)).mdifferentiableAt
            ((isOpen_extChartAt_target z₀).mem_nhds hw₀')).hasMFDerivAt))
    rw [hD a, hD b]
    have h := gram_eq_gramOfForm (V := EuclideanSpace ℝ (Fin d))
      (W := EuclideanSpace ℝ (Fin d)) rfl
      (g.inner ((extChartAt (𝓡 d) z₀).symm w₀) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) (extChartAt (𝓡 d) z₀).symm w₀)
      (ga := gradientFun g (yinf a) ((extChartAt (𝓡 d) z₀).symm w₀))
      (gb := gradientFun g (yinf b) ((extChartAt (𝓡 d) z₀).symm w₀))
      (la := (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yinf a) ((extChartAt (𝓡 d) z₀).symm w₀) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (lb := (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yinf b) ((extChartAt (𝓡 d) z₀).symm w₀) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (fun v => inner_gradientFun g (yinf a) _ v) (fun v => inner_gradientFun g (yinf b) _ v)
      ⟨eL, heL⟩
    calc _ = g.inner ((extChartAt (𝓡 d) z₀).symm w₀)
          (gradientFun g (yinf a) ((extChartAt (𝓡 d) z₀).symm w₀))
          (gradientFun g (yinf b) ((extChartAt (𝓡 d) z₀).symm w₀)) := by rw [hx0]
      _ = _ := h
  -- S5: the row Gram entries through the chart
  have hrowid : ∀ᶠ i in atTop, ∀ w ∈ K,
      rowPullbackForm ((X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t))
        (L.chart (ψ i)) c w ∈ range ((↑) : (EuclideanSpace ℝ (Fin d) ≃L[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →
      rowGramEntry (X (φ (ψ i))) (y (φ (ψ i))) t a b (L.chart (ψ i) (c.symm w)) =
        gramOfForm (rowPullbackForm ((X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t))
          (L.chart (ψ i)) c w)
          (fderiv ℝ (fun w => y (φ (ψ i)) a ((X (φ (ψ i))).T + t)
            (L.chart (ψ i) (c.symm w))) w)
          (fderiv ℝ (fun w => y (φ (ψ i)) b ((X (φ (ψ i))).T + t)
            (L.chart (ψ i) (c.symm w))) w) := by
    filter_upwards [hfd] with i hi w hw hR
    rw [fderiv_eq_of_hasFDerivAt_euclid (hi a w hw), fderiv_eq_of_hasFDerivAt_euclid (hi b w hw)]
    exact gram_eq_gramOfForm hfr
      (((X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t)).inner
        (L.chart (ψ i) (c.symm w)) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart (ψ i) ∘ c.symm) w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
      (la := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y (φ (ψ i)) a ((X (φ (ψ i))).T + t))
          (L.chart (ψ i) (c.symm w)) : E →L[ℝ] ℝ))
      (lb := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y (φ (ψ i)) b ((X (φ (ψ i))).T + t))
          (L.chart (ψ i) (c.symm w)) : E →L[ℝ] ℝ))
      (fun v => inner_gradientFun _ _ _ v) (fun v => inner_gradientFun _ _ _ v) hR
  -- S6: convergence of the arguments of `gramOfForm`
  have hT : Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      gramOfForm (rowPullbackForm ((X (φ (ψ p.1))).S.base.metric ((X (φ (ψ p.1))).T + t))
          (L.chart (ψ p.1)) c p.2)
        (fderiv ℝ (fun w => y (φ (ψ p.1)) a ((X (φ (ψ p.1))).T + t)
          (L.chart (ψ p.1) (c.symm w))) p.2)
        (fderiv ℝ (fun w => y (φ (ψ p.1)) b ((X (φ (ψ p.1))).T + t)
          (L.chart (ψ p.1) (c.symm w))) p.2))
      (atTop ×ˢ 𝓝 w₀) (𝓝 (gramOfForm (chartCoeff g z₀ w₀)
        (fderiv ℝ (fun w => yinf a (c.symm w)) w₀)
        (fderiv ℝ (fun w => yinf b (c.symm w)) w₀))) := by
    have hc := continuousAt_gramOfForm eL (fderiv ℝ (fun w => yinf a (c.symm w)) w₀)
      (fderiv ℝ (fun w => yinf b (c.symm w)) w₀)
    rw [heL] at hc
    exact hc.tendsto.comp (hG.prodMk_nhds ((hdY a).prodMk_nhds (hdY b)))
  -- S7: conclusion
  have hev : ∀ᶠ p in atTop ×ˢ 𝓝 w₀,
      |rowGramEntry (X (φ (ψ p.1))) (y (φ (ψ p.1))) t a b (L.chart (ψ p.1) (c.symm p.2)) -
        g.inner z₀ (gradientFun g (yinf a) z₀) (gradientFun g (yinf b) z₀)| ≤ ε := by
    have h1 := hT.eventually (Metric.closedBall_mem_nhds _ hε)
    have h2 := hG.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨eL, heL⟩)
    have h3 := hrowid.prod_mk (eventually_mem_set.mpr hKn)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    rw [hp3.1 p.2 hp3.2 hp2, hlimit, ← Real.dist_eq]
    exact hp1
  obtain ⟨pa, hpa, pb, hpb, hall⟩ := eventually_prod_iff.mp hev
  refine ⟨c.source ∩ c ⁻¹' {w | pb w},
    inter_mem (c.open_source.mem_nhds (mem_chart_source _ z₀))
      ((c.continuousAt (mem_chart_source _ z₀)).preimage_mem_nhds hpb), ?_⟩
  filter_upwards [hpa] with i hi z hz
  have h := hall hi hz.2
  rwa [c.left_inv hz.1] at h

end RicciFlow.Bamler.Structure
