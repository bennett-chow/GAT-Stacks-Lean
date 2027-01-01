/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeRadialChartsProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Analysis.Calculus.Compactness.SmoothConvergenceLocality
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! # The radial cone charts at one age over the slice cone limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776) with `k = n - 1`, `Δ = 1`, used in the proof of `Prop_eps_reg_codim_2`
(lines 5915–5935).

The frozen child `CodimTwoConeRadialChartsAtAgeStatementGen E n` of
`CodimTwoConeRadialChartsProof.lean` is closed here
(`codimTwoConeRadialChartsAtAgeGen_of_sliceConeLimit`) over one named child, stated on the
limit side:

* `CodimTwoSliceConeLimitAtAgeStatementGen E n`: after a further subsequence, a slice
  convergence `SliceConvergence` (Lane B's structure) at time `-a` onto an `n`-manifold
  `(N, g)` (the regular slice `ℛ_{-a}`), with the coordinates and the radial functions
  `qᵢ` converging in `C^∞` in the atlas charts of `N` to `y∞` and `q∞`, a cone map
  `Θ : Link × {s > 0} × ℝ^{n-1} → N` (injective, smooth, a local isometry for
  `ds² + |dy|²`, with `q∞ ∘ Θ = s²` and `y∞ ∘ Θ = y`), and the capture of the controlled row
  points by `ψᵢ ∘ Θ` of one compact set (`CodimTwoSliceConeLimitGen`).

Proved here (the assembly, items 4 and 5 of the source split):
* the transfer of atlas-chart `C^∞` convergence of functions through any fixed smooth map
  into `N` (`SliceConvergence.mapCInf_comp`);
* the transfer of the metric convergence of a slice convergence through any fixed smooth map
  into `N`, in coordinates on `{(z, v, w) : |v|, |w| < 2}` (`SliceConvergence.metric_comp`);
* the eventual smoothness and joint injectivity of the composite charts near compacta, and
  the exhaustion (`CodimTwoSliceConeLimitGen.toAgeCharts`).

For `n ≤ 1` the frozen statement holds outright: there are no bad rows
(`codimTwoConeRadialChartsAtAgeGen_of_le_one`).

## Faithfulness notes

* The frozen statement's quantifiers (`∀ s`, `∀ a`, then `∃ ψ`, link and charts at that
  age) are the source's: the subsequence of `Thm_limit_from_almost_cone` is chosen after the
  age, and `ν^∞_{-a}(𝒮_{-a}) = 0` is not assumed (the regular slice is a manifold for
  every `a`).
* The child asks for a further subsequence only once, before all its data; its link is the
  `0`-dimensional link `N` of the source, finite and nonempty since `#N = 2 e^{W∞} > 0`
  (`eq_vol_link`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Transfer of slice convergence through a fixed smooth map -/

section Transfer

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [IsManifold (𝓡 d) ∞ N] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A chart patch around a point of the domain of a continuous map into `N`. -/
theorem exists_chart_patch {D : Set V} (hD : IsOpen D) {Θ : V → N} (hΘ : ContinuousOn Θ D)
    {z₀ : V} (hz₀ : z₀ ∈ D) :
    ∃ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∃ r : ℝ, 0 < r ∧
      closedBall (c (Θ z₀)) r ⊆ c.target ∧
      IsOpen ((D ∩ Θ ⁻¹' c.source) ∩ (fun z => c (Θ z)) ⁻¹' ball (c (Θ z₀)) r) ∧
      z₀ ∈ (D ∩ Θ ⁻¹' c.source) ∩ (fun z => c (Θ z)) ⁻¹' ball (c (Θ z₀)) r := by
  set c := chartAt (EuclideanSpace ℝ (Fin d)) (Θ z₀)
  have hsrc : Θ z₀ ∈ c.source := mem_chart_source _ _
  obtain ⟨r, hr, hrt⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds (c.map_source hsrc))
  have hW1 : IsOpen (D ∩ Θ ⁻¹' c.source) := hΘ.isOpen_inter_preimage hD c.open_source
  have hcont : ContinuousOn (fun z => c (Θ z)) (D ∩ Θ ⁻¹' c.source) :=
    c.continuousOn.comp (hΘ.mono inter_subset_left) (fun z hz => hz.2)
  exact ⟨c, chart_mem_atlas _ _, r, hr, hrt, hcont.isOpen_inter_preimage hW1 isOpen_ball,
    ⟨⟨hz₀, hsrc⟩, mem_ball_self hr⟩⟩

omit [FiniteDimensional ℝ V] in
/-- The chart expression `c ∘ Θ` of a smooth map is smooth on the patch. -/
theorem contDiffOn_chart_comp {D : Set V} (hD : IsOpen D) {Θ : V → N}
    (hΘ : ContMDiffOn 𝓘(ℝ, V) (𝓡 d) ∞ Θ D) {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) :
    ContDiffOn ℝ ∞ (fun z => c (Θ z)) (D ∩ Θ ⁻¹' c.source) := by
  intro z hz
  have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c (Θ z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hz.2
  have h2 : ContMDiffAt 𝓘(ℝ, V) (𝓡 d) ∞ Θ z := (hΘ z hz.1).contMDiffAt (hD.mem_nhds hz.1)
  exact (contMDiffAt_iff_contDiffAt.mp (h1.comp z h2)).contDiffWithinAt

/-- **Transfer of function convergence.** If `Fᵢ ∘ ψᵢ → F∞` in `C^∞` in every atlas chart of
`N`, then `Fᵢ ∘ ψᵢ ∘ Θ → F∞ ∘ Θ` in `C^∞` on the domain of any smooth map `Θ` into `N`. -/
theorem SliceConvergence.mapCInf_comp (L : SliceConvergence X φ t g) {D : Set V}
    (hD : IsOpen D) {Θ : V → N} (hΘ : ContMDiffOn 𝓘(ℝ, V) (𝓡 d) ∞ Θ D)
    (F : ∀ i, (X (φ i)).M → ℝ) (hF : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (F i))
    {Finf : N → ℝ} (hFinf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ Finf)
    (hconv : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun i w => F i (L.chart i (c.symm w))) (fun w => Finf (c.symm w))) :
    MapCInfConvergenceOnCompacts D (fun i z => F i (L.chart i (Θ z))) (fun z => Finf (Θ z)) := by
  have hloc : ∀ z₀ : D, ∃ W : Set V, IsOpen W ∧ (z₀ : V) ∈ W ∧
      MapCInfConvergenceOnCompacts W (fun i z => F i (L.chart i (Θ z)))
        (fun z => Finf (Θ z)) := by
    rintro ⟨z₀, hz₀⟩
    obtain ⟨c, hc, r, hr, hrt, hW, hz₀W⟩ := exists_chart_patch (d := d) hD hΘ.continuousOn hz₀
    set U := ball (c (Θ z₀)) r
    have hUt : U ⊆ c.target := ball_subset_closedBall.trans hrt
    have hcK : IsCompact (c.symm '' closedBall (c (Θ z₀)) r) :=
      (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hrt)
    have hsymm : ∀ w ∈ U, ContMDiffAt (𝓡 d) (𝓡 d) ∞ c.symm w := fun w hw =>
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) (hUt hw)
    have hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun w => F i (L.chart i (c.symm w))) U := by
      filter_upwards [hF, L.exhausts _ hcK] with i hFi hi w hw
      have h2 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart i) (c.symm w) :=
        (L.chart_smooth i).contMDiffAt
          ((L.domain_open i).mem_nhds (hi ⟨w, ball_subset_closedBall hw, rfl⟩))
      exact (contMDiffAt_iff_contDiffAt.mp
        (hFi.contMDiffAt.comp w (h2.comp w (hsymm w hw)))).contDiffWithinAt
    have hg : ContDiffOn ℝ ∞ (fun w => Finf (c.symm w)) U := fun w hw =>
      (contMDiffAt_iff_contDiffAt.mp
        (hFinf.contMDiffAt.comp w (hsymm w hw))).contDiffWithinAt
    have hσ : ContDiffOn ℝ ∞ (fun z => c (Θ z))
        ((D ∩ Θ ⁻¹' c.source) ∩ (fun z => c (Θ z)) ⁻¹' U) :=
      (contDiffOn_chart_comp hD hΘ hc).mono inter_subset_left
    have hmap : MapsTo (fun z => c (Θ z))
        ((D ∩ Θ ⁻¹' c.source) ∩ (fun z => c (Θ z)) ⁻¹' U) U := fun z hz => hz.2
    have hconvU : MapCInfConvergenceOnCompacts U (fun i w => F i (L.chart i (c.symm w)))
        (fun w => Finf (c.symm w)) := fun K hK hKU => hconv c hc K hK (hKU.trans hUt)
    have h := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth hW isOpen_ball _ _ _
      hconvU hf hg hσ hmap
    refine ⟨_, hW, hz₀W, h.congr hW (fun i z hz => ?_) (fun z hz => ?_)⟩
    · simp only [c.left_inv hz.1.2]
    · simp only [c.left_inv hz.1.2]
  choose W hWo hzW hWc using hloc
  exact mapCInfConvergenceOnCompacts_of_open_cover D W hWo
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩) _ _ hWc

omit [FiniteDimensional ℝ E] in
/-- `rowSliceMetricCoord` is bilinear: scaling both vectors by `s` scales it by `s²`. -/
theorem rowSliceMetricCoord_smul_smul {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (gM : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : N → M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (q v w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    rowSliceMetricCoord gM ψ c (q, s • v, s • w) =
      s * s * rowSliceMetricCoord gM ψ c (q, v, w) := by
  have hB : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
      (x y : EuclideanSpace ℝ (Fin d)), B (A (s • x)) (A (s • y)) = s * s * B (A x) (A y) := by
    intro B A x y
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  exact hB _ _ _ _

omit [IsManifold (𝓡 d) ∞ N] in
/-- `sliceMetricCoord` is bilinear: scaling both vectors by `s` scales it by `s²`. -/
theorem sliceMetricCoord_smul_smul [IsManifold (𝓡 d) ∞ N] (g : SmoothRiemannianMetric (𝓡 d) N)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (q v w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    sliceMetricCoord g c (q, s • v, s • w) = s * s * sliceMetricCoord g c (q, v, w) := by
  have hB : ∀ (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (x y : EuclideanSpace ℝ (Fin d)), B (A (s • x)) (A (s • y)) = s * s * B (A x) (A y) := by
    intro B A x y
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  exact hB _ _ _ _

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 d) ∞ N] in
/-- The coordinate expression of a pulled back row metric is smooth where the composite
chart is smooth. -/
theorem rowSliceMetricCoord_contDiffOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (gM : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : N → M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hψ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ ∘ c.symm) U) :
    ContDiffOn ℝ ∞ (rowSliceMetricCoord gM ψ c) (U ×ˢ univ) := by
  have hP := gM.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp) hU hψ
  have h1 := hP.comp contDiffOn_fst (fun q (hq : q ∈ U ×ˢ
    (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) => hq.1)
  have h2 := h1.clm_apply (contDiff_fst.comp contDiff_snd).contDiffOn
  have h3 := h2.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn
  exact h3.congr fun q _ => rfl

/-- Constant multiples of `C^∞`-convergent maps, eventually smooth on an open set, converge. -/
theorem mapCInfConvergenceOnCompacts_const_mul {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set W} (hU : IsOpen U) {f : ℕ → W → ℝ} {f₀ : W → ℝ}
    (h : MapCInfConvergenceOnCompacts U f f₀) (hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) U)
    (hf₀ : ContDiffOn ℝ ∞ f₀ U) (κ : ℝ) :
    MapCInfConvergenceOnCompacts U (fun i x => κ * f i x) (fun x => κ * f₀ x) := by
  intro K hK hKU p ε hε
  obtain ⟨k0, hk0⟩ := h K hK hKU p (ε / (|κ| + 1)) (by positivity)
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp hf
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  have hxU := hKU hx
  have hle : ((r : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have hd : ContDiffAt ℝ r (fun y => f k y - f₀ y) x :=
    (((hk1 k (le_of_max_le_right hk)).sub hf₀).contDiffAt (hU.mem_nhds hxU)).of_le hle
  have heq : (fun y => κ * f k y - κ * f₀ y) = κ • (fun y => f k y - f₀ y) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hb := hk0 k (le_of_max_le_left hk) r hr x hx
  unfold mapDerivNorm at hb ⊢
  rw [heq, iteratedFDeriv_const_smul_apply hd, norm_smul, Real.norm_eq_abs]
  have hκ : 0 < |κ| + 1 := by positivity
  calc |κ| * ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖ ≤ |κ| * (ε / (|κ| + 1)) := by
        gcongr
    _ ≤ (|κ| + 1) * (ε / (|κ| + 1)) := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ ε hκ.ne'

/-- **Transfer of metric convergence.** For a smooth map `Θ` into `N`, the pulled back row
metrics `(ψᵢ ∘ Θ)^* gᵢ` converge in coordinates to `Θ^* g`, in `C^∞` on compact subsets of
`D × {|v| < 2} × {|w| < 2}`. -/
theorem SliceConvergence.metric_comp (L : SliceConvergence X φ t g) {D : Set V}
    (hD : IsOpen D) {Θ : V → N} (hΘ : ContMDiffOn 𝓘(ℝ, V) (𝓡 d) ∞ Θ D) :
    MapCInfConvergenceOnCompacts (D ×ˢ ball (0 : V) 2 ×ˢ ball (0 : V) 2)
      (fun i q => ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (L.chart i (Θ q.1))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => L.chart i (Θ z)) q.1 q.2.1)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => L.chart i (Θ z)) q.1 q.2.2))
      (fun q => g.inner (Θ q.1) (mfderiv 𝓘(ℝ, V) (𝓡 d) Θ q.1 q.2.1)
        (mfderiv 𝓘(ℝ, V) (𝓡 d) Θ q.1 q.2.2)) := by
  have hloc : ∀ z₀ : D, ∃ W : Set V, IsOpen W ∧ (z₀ : V) ∈ W ∧
      MapCInfConvergenceOnCompacts (W ×ˢ ball (0 : V) 2 ×ˢ ball (0 : V) 2)
      (fun i q => ((X (φ i)).S.base.metric ((X (φ i)).T + t)).inner (L.chart i (Θ q.1))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => L.chart i (Θ z)) q.1 q.2.1)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => L.chart i (Θ z)) q.1 q.2.2))
      (fun q => g.inner (Θ q.1) (mfderiv 𝓘(ℝ, V) (𝓡 d) Θ q.1 q.2.1)
        (mfderiv 𝓘(ℝ, V) (𝓡 d) Θ q.1 q.2.2)) := by
    rintro ⟨z₀, hz₀⟩
    obtain ⟨c, hc, r, hr, hrt, hW, hz₀W⟩ := exists_chart_patch (d := d) hD hΘ.continuousOn hz₀
    set U := ball (c (Θ z₀)) r with hUdef
    have hUt : U ⊆ c.target := ball_subset_closedBall.trans hrt
    set W₁ := (D ∩ Θ ⁻¹' c.source) ∩ (fun z => c (Θ z)) ⁻¹' U with hW₁def
    set σ : V → EuclideanSpace ℝ (Fin d) := fun z => c (Θ z) with hσdef
    have hσ : ContDiffOn ℝ ∞ σ W₁ := (contDiffOn_chart_comp hD hΘ hc).mono inter_subset_left
    have hDσc : ContinuousOn (fderiv ℝ σ) W₁ :=
      (hσ.fderiv_of_isOpen hW (m := 0) (by simp)).continuousOn
    set Λ := ‖fderiv ℝ σ z₀‖ + 1 with hΛdef
    have hΛ : 0 < Λ := by positivity
    have hev : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ σ z‖ < Λ :=
      ((hDσc z₀ hz₀W).continuousAt (hW.mem_nhds hz₀W)).norm.eventually
        (gt_mem_nhds (lt_add_one _))
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hW.mem_nhds hz₀W) hev)
    set lam : ℝ := 2 * Λ with hlamdef
    have hlam : 0 < lam := by positivity
    set H : V × V × V → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) :=
      fun q => (σ q.1, lam⁻¹ • fderiv ℝ σ q.1 q.2.1, lam⁻¹ • fderiv ℝ σ q.1 q.2.2) with hHdef
    set D' := ball z₀ ρ ×ˢ ball (0 : V) 2 ×ˢ ball (0 : V) 2 with hD'def
    set U' := U ×ˢ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin d)) 1 with hU'def
    have hD' : IsOpen D' := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
    have hU' : IsOpen U' := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
    have hsmall : ∀ z ∈ ball z₀ ρ, ∀ v ∈ ball (0 : V) 2,
        lam⁻¹ • fderiv ℝ σ z v ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      intro z hz v hv
      rw [mem_ball_zero_iff] at hv ⊢
      have hA : ‖fderiv ℝ σ z‖ < Λ := (hρs hz).2
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, inv_mul_lt_iff₀ hlam]
      calc ‖fderiv ℝ σ z v‖ ≤ ‖fderiv ℝ σ z‖ * ‖v‖ := (fderiv ℝ σ z).le_opNorm v
        _ ≤ Λ * ‖v‖ := by gcongr
        _ < Λ * 2 := by gcongr
        _ = lam * 1 := by rw [hlamdef]; ring
    have hHmap : MapsTo H D' U' := by
      rintro ⟨z, v, w⟩ ⟨hz, hv, hw⟩
      exact ⟨((hρs hz).1).2, hsmall z hz v hv, hsmall z hz w hw⟩
    have hσ' : ContDiffOn ℝ ∞ σ (ball z₀ ρ) := hσ.mono fun z hz => (hρs hz).1
    have hH : ContDiffOn ℝ ∞ H D' := by
      have hDσ' : ContDiffOn ℝ ∞ (fderiv ℝ σ) (ball z₀ ρ) :=
        hσ'.fderiv_of_isOpen isOpen_ball (by simp)
      have h1 : ContDiffOn ℝ ∞ (fun q : V × V × V => σ q.1) D' :=
        hσ'.comp contDiffOn_fst (fun q hq => hq.1)
      have h2 : ContDiffOn ℝ ∞ (fun q : V × V × V => fderiv ℝ σ q.1) D' :=
        hDσ'.comp contDiffOn_fst (fun q hq => hq.1)
      exact h1.prodMk (((h2.clm_apply (contDiff_fst.comp contDiff_snd).contDiffOn).const_smul
        lam⁻¹).prodMk ((h2.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn).const_smul
        lam⁻¹))
    have hcK : IsCompact (c.symm '' closedBall (c (Θ z₀)) r) :=
      (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hrt)
    have hsymm : ∀ w ∈ U, ContMDiffAt (𝓡 d) (𝓡 d) ∞ c.symm w := fun w hw =>
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) (hUt hw)
    have hconvU' : MapCInfConvergenceOnCompacts U'
        (fun i => rowSliceMetricCoord ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i) c)
        (sliceMetricCoord g c) := by
      intro Q hQ hQU p
      have hK1 : IsCompact (Prod.fst '' Q) := hQ.image continuous_fst
      have hK1t : Prod.fst '' Q ⊆ c.target := by
        rintro _ ⟨q, hq, rfl⟩
        exact hUt (hQU hq).1
      refine (L.metric_converges c hc _ hK1t hK1 p).mono_set ?_
      intro q hq
      exact ⟨⟨q, hq, rfl⟩, ball_subset_closedBall (hQU hq).2.1,
        ball_subset_closedBall (hQU hq).2.2⟩
    have hψs : ∀ᶠ i in atTop, ∀ w ∈ U,
        ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) w := by
      filter_upwards [L.exhausts _ hcK] with i hi w hw
      exact ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds
        (hi ⟨w, ball_subset_closedBall hw, rfl⟩))).comp w (hsymm w hw)
    have hf : ∀ᶠ i in atTop, ContDiffOn ℝ ∞
        (rowSliceMetricCoord ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i) c) U' := by
      filter_upwards [hψs] with i hi
      exact (rowSliceMetricCoord_contDiffOn _ _ c isOpen_ball
        (fun w hw => (hi w hw).contMDiffWithinAt)).mono
        (prod_mono subset_rfl (subset_univ _))
    have hg : ContDiffOn ℝ ∞ (sliceMetricCoord g c) U' :=
      (sliceMetricCoord_contDiffOn g hc).mono (prod_mono hUt (subset_univ _))
    have h := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth hD' hU' _ _ H
      hconvU' hf hg hH hHmap
    have hFH : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun q => rowSliceMetricCoord
        ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i) c (H q)) D' :=
      hf.mono fun i hi => hi.comp hH hHmap
    have h2 := mapCInfConvergenceOnCompacts_const_mul hD' h hFH (hg.comp hH hHmap) (lam * lam)
    refine ⟨ball z₀ ρ, isOpen_ball, mem_ball_self hρ, h2.congr_eventually hD' ?_ ?_⟩
    · filter_upwards [hψs] with i hi
      rintro ⟨z, v, w⟩ ⟨hz, hv, hw⟩
      have hzW₁ : z ∈ W₁ := (hρs hz).1
      have hΘz : c.symm (σ z) = Θ z := c.left_inv hzW₁.1.2
      have heq : (fun z => L.chart i (Θ z)) =ᶠ[𝓝 z] (L.chart i ∘ c.symm) ∘ σ := by
        filter_upwards [hW.mem_nhds hzW₁] with z' hz'
        simp only [Function.comp_apply, hσdef, c.left_inv hz'.1.2]
      have hσd : MDifferentiableAt 𝓘(ℝ, V) (𝓡 d) σ z :=
        (contMDiffAt_iff_contDiffAt.mpr (hσ.contDiffAt (hW.mem_nhds hzW₁))).mdifferentiableAt
          (by simp)
      have hψd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (σ z) :=
        (hi (σ z) hzW₁.2).mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => L.chart i (Θ z)) z =
          (mfderiv (𝓡 d) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (σ z)).comp (fderiv ℝ σ z) := by
        rw [heq.mfderiv_eq, mfderiv_comp z hψd hσd, mfderiv_eq_fderiv]
        rfl
      have hsc := rowSliceMetricCoord_smul_smul ((X (φ i)).S.base.metric ((X (φ i)).T + t))
        (L.chart i) c (σ z) (lam⁻¹ • fderiv ℝ σ z v) (lam⁻¹ • fderiv ℝ σ z w) lam
      rw [smul_inv_smul₀ hlam.ne', smul_inv_smul₀ hlam.ne'] at hsc
      dsimp only
      rw [← hsc, hmf]
      simp only [rowSliceMetricCoord]
      rw [hΘz]
      rfl
    · rintro ⟨z, v, w⟩ ⟨hz, hv, hw⟩
      have hzW₁ : z ∈ W₁ := (hρs hz).1
      have hΘz : c.symm (σ z) = Θ z := c.left_inv hzW₁.1.2
      have heq : Θ =ᶠ[𝓝 z] c.symm ∘ σ := by
        filter_upwards [hW.mem_nhds hzW₁] with z' hz'
        simp only [Function.comp_apply, hσdef, c.left_inv hz'.1.2]
      have hσd : MDifferentiableAt 𝓘(ℝ, V) (𝓡 d) σ z :=
        (contMDiffAt_iff_contDiffAt.mpr (hσ.contDiffAt (hW.mem_nhds hzW₁))).mdifferentiableAt
          (by simp)
      have hsd : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm (σ z) :=
        (hsymm (σ z) hzW₁.2).mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, V) (𝓡 d) Θ z =
          (mfderiv (𝓡 d) (𝓡 d) c.symm (σ z)).comp (fderiv ℝ σ z) := by
        rw [heq.mfderiv_eq, mfderiv_comp z hsd hσd, mfderiv_eq_fderiv]
        rfl
      have hsc := sliceMetricCoord_smul_smul g c (σ z) (lam⁻¹ • fderiv ℝ σ z v)
        (lam⁻¹ • fderiv ℝ σ z w) lam
      rw [smul_inv_smul₀ hlam.ne', smul_inv_smul₀ hlam.ne'] at hsc
      dsimp only
      rw [← hsc, hmf]
      simp only [sliceMetricCoord]
      rw [hΘz]
      rfl
  choose W hWo hzW hWc using hloc
  refine mapCInfConvergenceOnCompacts_of_open_cover _
    (fun z => W z ×ˢ ball (0 : V) 2 ×ˢ ball (0 : V) 2)
    (fun z => (hWo z).prod (isOpen_ball.prod isOpen_ball)) ?_ _ _ hWc
  rintro ⟨z, v, w⟩ ⟨hz, hv, hw⟩
  exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩, hv, hw⟩

end Transfer

/-! ## The slice cone limit -/

/-- **The slice cone limit at age `a` along `σ`** (`Thm_limit_from_almost_cone`, lines
5742–5776, `k = n - 1`, `Δ = 1`, at the slice `-a`): a slice convergence onto an `n`-manifold
`(N, g)`, the `C^∞` limits `y∞`, `q∞` of the coordinates and of the radial functions
`qᵢ = 4a(fᵢ - Wᵢ) - Σ (yʲᵢ)²` in the atlas charts of `N`, a cone map
`Θ : Link × {s > 0} × ℝ^{n-1} → N` which is injective, smooth and a local isometry for
`ds² + |dy|²`, with `q∞ ∘ Θ = s²` and `y∞ ∘ Θ = y`, and the capture of the controlled row
points (`coneGoodSet`) by the images under `ψᵢ ∘ Θ` of one compact subset of `{s > 0}`. -/
structure CodimTwoSliceConeLimitGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (σ : ℕ → ℕ) (Link : Type)
    (a : ℝ) where
  /-- The limit slice (the regular part `ℛ_{-a}`). -/
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) Carrier]
  [smooth : IsManifold (𝓡 n) ∞ Carrier]
  /-- The limit metric `g∞_{-a}`. -/
  metric : SmoothRiemannianMetric (𝓡 n) Carrier
  /-- The smooth convergence of the rows at time `Tᵢ - a` (Paper II, Theorems 9.31, 9.58). -/
  conv : SliceConvergence (fun i => (X i).toLimitRow) σ (-a) metric
  /-- The limit coordinates `y∞`. -/
  coord : Fin (codimTwoSplitDim n) → Carrier → ℝ
  coord_smooth : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coord j)
  coord_converges : ∀ j, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Carrier,
    MapCInfConvergenceOnCompacts c.target
      (fun i w => y (σ i) j ((X (σ i)).T - a) (conv.chart i (c.symm w)))
      (fun w => coord j (c.symm w))
  /-- The limit radial function `q∞`. -/
  radialLimit : Carrier → ℝ
  radialLimit_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ radialLimit
  radial_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Carrier,
    MapCInfConvergenceOnCompacts c.target
      (fun i w => (X (σ i)).radial (y (σ i)) ((X (σ i)).T - a) (conv.chart i (c.symm w)))
      (fun w => radialLimit (c.symm w))
  /-- The cone map `Link × {s > 0} × ℝ^{n-1} → {q∞ > 0}`. -/
  cone : Link → ConeHalfModel (codimTwoSplitDim n) → Carrier
  cone_smooth : ∀ b, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 n) ∞ (cone b)
    {z | 0 < z.1}
  cone_injOn : InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => cone w.1 w.2)
    (univ ×ˢ {z | 0 < z.1})
  /-- `Θ^* g∞ = ds² + |dy|²`. -/
  cone_isometry : ∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
    ∀ v w : ConeHalfModel (codimTwoSplitDim n),
      metric.inner (cone b z)
        (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 n) (cone b) z v)
        (mfderiv 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) (𝓡 n) (cone b) z w) =
      coneEuclideanMetricCoord (codimTwoSplitDim n) (z, v, w)
  /-- `q∞ ∘ Θ = s²`. -/
  cone_radial : ∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
    radialLimit (cone b z) = z.1 ^ 2
  /-- `y∞ ∘ Θ = y`. -/
  cone_coord : ∀ b (z : ConeHalfModel (codimTwoSplitDim n)), 0 < z.1 →
    ∀ j, coord j (cone b z) = z.2 j
  /-- The controlled row points are eventually in `ψᵢ ∘ Θ` of one compact set. -/
  capture : ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧
      ∀ᶠ i in atTop, (X (σ i)).coneGoodSet (y (σ i)) ((X (σ i)).T - a) ρ ⊆
        ⋃ b, conv.chart i '' (cone b '' K)

attribute [instance] CodimTwoSliceConeLimitGen.topology CodimTwoSliceConeLimitGen.charted
  CodimTwoSliceConeLimitGen.smooth

variable (E) in
/-- **Child (the slice cone limit; `Thm_limit_from_almost_cone`, lines 5742–5776, with
`k = n - 1`, `Δ = 1`, used at lines 5915–5935).** Under the hypotheses of
`CodimTwoConeRadialChartsAtAgeStatementGen`, along any subsequence `s` and at any age
`a ∈ (1, 2)`, after a further subsequence `ψ` there is a slice cone limit at age `a` over a
finite nonempty link.

Why true. Along `φ` the rows `𝔽`-converge (`IsBadRowSlabLimit`), so by Paper II, Theorems
9.31 and 9.58, they converge smoothly on the regular part `ℛ` through time-preserving maps
`ψᵢ`; their slice `-a` is a `SliceConvergence` onto the `n`-manifold `ℛ_{-a}` (curvature
radius and kernel floors on compacta of `ℛ`). By the first assertion of
`Thm_limit_from_almost_cone` (source line 5795: Theorems `Thm_limit_from_strong_splitting`,
`Thm_limit_from_static`, `Thm_limit_from_selfsimilar`), after a subsequence `yⁱ → y∞`,
`fᵢ → f∞`, `Wᵢ → W∞`, hence `qᵢ → q∞`, locally smoothly. Since `k = n - 1 = n - Δ`, the
Claim `eq_tdrrm_q_bound` (`r_Rm ≥ c(Y) √q∞`, from the working assumption) makes the flows of
`∇y∞_j` and `∇q∞` complete, so `ℛ = (M'∞ × ℝ^{n-1}) × ℝ₋` and `{q∞ > 0} ⊂ M'∞` is a cone
`N × ℝ₊` with `g∞ = (d√q∞)² + q∞ g^N` over a compact `0`-dimensional, hence finite, link `N`;
at the slice `-a` this gives `Θ(b, s, y) = ((b, s), y)` with `q∞ ∘ Θ = s²`, `y∞ ∘ Θ = y`,
`Θ^* g∞ = ds² + |dy|²`. The link is nonempty: `#N = 2 e^{W∞} > 0` (`eq_vol_link`).
Controlled row points (`r_Rm ≥ ρ`, `fᵢ ≤ ρ⁻¹`, `qᵢ ≥ ρ` at time `Tᵢ - a`) have, after any
subsequence, `𝔽`-limits in `ℛ_{-a}` with `q∞ ≥ ρ`, `f∞ ≤ ρ⁻¹`, i.e. in
`Θ(N × {√ρ ≤ s, s² + |y|² ≤ 4a(ρ⁻¹ + Y)})`; by the usual contradiction argument they are
eventually in `ψᵢ ∘ Θ` of the compact set `{√ρ/2 ≤ s ≤ R, |y| ≤ R}`, `R` large. -/
def CodimTwoSliceConeLimitAtAgeStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a ∈ Ioo (1 : ℝ) 2,
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Link : Type) (_ : Fintype Link), Nonempty Link ∧
          Nonempty (CodimTwoSliceConeLimitGen X y (fun i => φ (s (ψ i))) Link a)

/-! ## Smoothness of the row functions at the age -/

/-- The time `T - a`, `a ∈ (1, 2)`, lies in the splitting band once the tolerance is at most
`1/2`. -/
theorem CodimTwoBadRowGen.sub_mem_splittingBand {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    (h : Z.tolerance ≤ 1 / 2) :
    Z.T - a ∈ Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) := by
  have htm := Z.tolerance_mem
  have h2 : (2 : ℝ) ≤ Z.tolerance⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) htm.1]
    linarith
  simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
  constructor <;> linarith [ha.1, ha.2, htm.2]

/-- Eventually the coordinates and the radial functions at time `Tᵢ - a` are smooth. -/
theorem eventually_coord_radial_contMDiff {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) :
    ∀ᶠ i in atTop, (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (σ i) j ((X (σ i)).T - a))) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ((X (σ i)).radial (y (σ i)) ((X (σ i)).T - a)) := by
  have htolσ : Tendsto (fun i => (X (σ i)).tolerance) atTop (𝓝 0) :=
    htol.comp hσ.tendsto_atTop
  filter_upwards [htolσ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
  have hb := (X (σ i)).sub_mem_splittingBand ha hi
  have hy : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (σ i) j ((X (σ i)).T - a)) := fun j =>
    splitting_component_contMDiff ((hsplit (σ i)).smooth j) hb
  refine ⟨hy, ?_⟩
  have h1 := kernelPotential_contMDiff (X (σ i)).toLimitRow.heatKernel hb.1
    (sub_lt_self _ (by linarith [ha.1] : (0 : ℝ) < a)) le_rfl (X (σ i)).p
  exact (contMDiff_const.mul (h1.sub contMDiff_const)).sub
    (contMDiff_finsetSum fun j _ => (hy j).pow 2)

/-! ## The radial cone charts from the slice cone limit -/

namespace CodimTwoSliceConeLimitGen

variable {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
  {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {σ : ℕ → ℕ} {Link : Type} {a : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The half-space `{s > 0}` is open. -/
theorem isOpen_halfSpace (k : ℕ) : IsOpen {z : ConeHalfModel k | 0 < z.1} :=
  isOpen_lt continuous_const continuous_fst

/-- **Eventual embedding.** Near every compact subset of `{s > 0}` the composite charts
`ψᵢ ∘ Θ` are eventually smooth and jointly injective. -/
theorem chart_local [Finite Link] (G : CodimTwoSliceConeLimitGen X y σ Link a)
    (K : Set (ConeHalfModel (codimTwoSplitDim n))) (hK : IsCompact K) (hKs : K ⊆ {z | 0 < z.1}) :
    ∀ᶠ i in atTop,
      ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)), IsOpen U ∧ K ⊆ U ∧
        (∀ b : Link, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞
          (fun z => G.conv.chart i (G.cone b z)) U) ∧
        InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) =>
          G.conv.chart i (G.cone w.1 w.2)) (univ ×ˢ U) := by
  have hKc : IsCompact (⋃ b, G.cone b '' K) :=
    isCompact_iUnion fun b => hK.image_of_continuousOn ((G.cone_smooth b).continuousOn.mono hKs)
  filter_upwards [G.conv.exhausts _ hKc] with i hi
  refine ⟨{z | 0 < z.1} ∩ ⋂ b, ({z | 0 < z.1} ∩ G.cone b ⁻¹' G.conv.domain i), ?_, ?_, ?_, ?_⟩
  · exact (isOpen_halfSpace _).inter (isOpen_iInter_of_finite fun b =>
      (G.cone_smooth b).continuousOn.isOpen_inter_preimage (isOpen_halfSpace _)
        (G.conv.domain_open i))
  · intro z hz
    exact ⟨hKs hz, mem_iInter.2 fun b => ⟨hKs hz, hi (mem_iUnion.2 ⟨b, z, hz, rfl⟩)⟩⟩
  · intro b
    exact (G.conv.chart_smooth i).comp ((G.cone_smooth b).mono fun z hz => hz.1)
      fun z hz => (mem_iInter.1 hz.2 b).2
  · rintro ⟨b₁, z₁⟩ ⟨-, h₁⟩ ⟨b₂, z₂⟩ ⟨-, h₂⟩ h12
    have h := G.conv.chart_injOn i (mem_iInter.1 h₁.2 b₁).2 (mem_iInter.1 h₂.2 b₂).2 h12
    exact G.cone_injOn ⟨mem_univ _, h₁.1⟩ ⟨mem_univ _, h₂.1⟩ h

/-- **The radial cone charts at age `a` from the slice cone limit.** -/
def toAgeCharts [Fintype Link] (G : CodimTwoSliceConeLimitGen X y σ Link a)
    (hσ : StrictMono σ) (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) (ha : a ∈ Ioo (1 : ℝ) 2) :
    CodimTwoConeRadialAgeChartsGen X y σ Link a where
  chart i b z := G.conv.chart i (G.cone b z)
  chart_local K hK hKs := G.chart_local K hK hKs
  coordinate_converges b j := by
    have h := G.conv.mapCInf_comp (isOpen_halfSpace _) (G.cone_smooth b)
      (fun i => y (σ i) j ((X (σ i)).T - a))
      ((eventually_coord_radial_contMDiff hσ htol hsplit ha).mono fun _ hi => hi.1 j)
      (G.coord_smooth j) (G.coord_converges j)
    exact h.congr (isOpen_halfSpace _) (fun _ _ _ => rfl)
      (fun z hz => (G.cone_coord b z hz j).symm)
  radial_converges b := by
    have h := G.conv.mapCInf_comp (isOpen_halfSpace _) (G.cone_smooth b)
      (fun i => (X (σ i)).radial (y (σ i)) ((X (σ i)).T - a))
      ((eventually_coord_radial_contMDiff hσ htol hsplit ha).mono fun _ hi => hi.2)
      G.radialLimit_smooth G.radial_converges
    exact h.congr (isOpen_halfSpace _) (fun _ _ _ => rfl)
      (fun z hz => (G.cone_radial b z hz).symm)
  metric_converges b K hK hKs p := by
    have h := G.conv.metric_comp (isOpen_halfSpace _) (G.cone_smooth b)
    have h' := h.congr ((isOpen_halfSpace _).prod (isOpen_ball.prod isOpen_ball))
      (Φ' := fun i => coneChartMetricCoord ((X (σ i)).S.base.metric ((X (σ i)).T - a))
        (fun z => G.conv.chart i (G.cone b z)))
      (Φ'inf := coneEuclideanMetricCoord (codimTwoSplitDim n))
      (fun i q _ => by rw [sub_eq_add_neg]; rfl)
      (fun q hq => (G.cone_isometry b q.1 hq.1 q.2.1 q.2.2).symm)
    exact h' _ (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
      (prod_mono hKs (prod_mono (closedBall_subset_ball (by norm_num))
        (closedBall_subset_ball (by norm_num)))) p
  exhausts ρ hρ := by
    obtain ⟨K, hK, hKs, hev⟩ := G.capture ρ hρ
    refine ⟨K, hK, hKs, hev.mono fun i hi x hx => ?_⟩
    obtain ⟨b, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.1 (hi hx)
    exact mem_iUnion.2 ⟨b, z, hz, rfl⟩

end CodimTwoSliceConeLimitGen

/-! ## The glue -/

/-- **The radial cone charts at one age (`Thm_limit_from_almost_cone`, lines 5742–5776) over
the slice cone limit.** -/
theorem codimTwoConeRadialChartsAtAgeGen_of_sliceConeLimit {n : ℕ}
    (hL : CodimTwoSliceConeLimitAtAgeStatementGen.{u} E n) :
    CodimTwoConeRadialChartsAtAgeStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  obtain ⟨ψ, hψ, Link, hfin, hne, ⟨G⟩⟩ :=
    hL hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  exact ⟨ψ, hψ, Link, hfin, hne, ⟨G.toAgeCharts ((hRC.1.comp hs).comp hψ) htol hsplit ha⟩⟩

/-- **Dimension at most one**: there are no bad rows, so the statement holds outright. -/
theorem codimTwoConeRadialChartsAtAgeGen_of_le_one {n : ℕ} (hn : n ≤ 1) :
    CodimTwoConeRadialChartsAtAgeStatementGen.{u} E n := by
  intro _ hE Y X
  exact ((X 0).not_finrank_le_one hE hn).elim

end RicciFlow.Bamler.Structure
