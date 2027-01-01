/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLocalChildren

/-! # Theorem 15.50 (iv): `C²` extraction of the splitting maps in a chart, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`thm1550RowSliceChartSplitJet` proves the row child `Thm1550RowSliceChartSplitJetStatement E k`
(`Thm1550RowSliceChartLocalChildren.lean`).

* The second clause of `Thm1550Converges` at `p = 2` bounds `‖D^r(ỹ_j - ỹ∞)‖`, `r ≤ 2`, on the
  compact `K ⊆ c'.target`.
* `ỹ∞ = y∞ ∘ c'⁻¹` is smooth on `c'.target` (first part of that clause). Eventually `ψ_j` is
  smooth on an open `V ⊇ c'⁻¹ K` (`thm1550RTR_eventually_embedding`) and `T_j + s` lies in the
  splitting band (`thm1550KWT_exists_band`, `εⱼ → 0`), so `y_j(T_j + s)` is smooth
  (`splitting_component_contMDiff`) and `ỹ_j` is smooth on `U = c'.target ∩ c'⁻¹⁻¹ V ⊇ K`.
* On `U` the first and second coordinate derivatives of the difference are the differences of
  the derivatives (`thm1550RSJ_abs_d1_sub_le`, `thm1550RSJ_abs_d2_sub_le`), and they are bounded
  by `‖D¹(ỹ_j - ỹ∞)‖`, `‖D²(ỹ_j - ỹ∞)‖` (`‖e_a‖ = 1`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Coordinate derivatives of differences -/

section Generic

variable {d : ℕ}

/-- The standard basis vectors are unit vectors. -/
theorem thm1550RSJ_norm_rsclE (a : Fin d) : ‖(rsclE a : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  simp [rsclE]

/-- On an open set where both are smooth, `|∂_a f - ∂_a g| ≤ ‖D¹(f - g)‖`. -/
theorem thm1550RSJ_abs_d1_sub_le {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) (a : Fin d) :
    |rsclD1 f z a - rsclD1 g z a| ≤ ‖iteratedFDeriv ℝ 1 (fun y => f y - g y) z‖ := by
  have hfd : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hgd : DifferentiableAt ℝ g z :=
    (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have h : rsclD1 f z a - rsclD1 g z a = fderiv ℝ (fun y => f y - g y) z (rsclE a) := by
    simp only [rsclD1]
    rw [show (fun y => f y - g y) = f - g from rfl, (hfd.hasFDerivAt.sub hgd.hasFDerivAt).fderiv,
      sub_apply]
  rw [h, norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fun y => f y - g y) z (rsclE a)‖
      ≤ ‖fderiv ℝ (fun y => f y - g y) z‖ * ‖(rsclE a : EuclideanSpace ℝ (Fin d))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fun y => f y - g y) z‖ := by rw [thm1550RSJ_norm_rsclE, mul_one]

/-- On an open set where both are smooth, `|∂_a∂_b f - ∂_a∂_b g| ≤ ‖D²(f - g)‖`. -/
theorem thm1550RSJ_abs_d2_sub_le {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) (a b : Fin d) :
    |rsclD2 f z a b - rsclD2 g z a b| ≤ ‖iteratedFDeriv ℝ 2 (fun y => f y - g y) z‖ := by
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun y => f y - g y with hh
  have hf1 : ContDiffOn ℝ ∞ (fun z' => fderiv ℝ f z' (rsclE b)) U :=
    (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hg1 : ContDiffOn ℝ ∞ (fun z' => fderiv ℝ g z' (rsclE b)) U :=
    (hg.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  have heq : (fun z' => fderiv ℝ h z' (rsclE b)) =ᶠ[𝓝 z]
      fun z' => fderiv ℝ f z' (rsclE b) - fderiv ℝ g z' (rsclE b) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    have hfy := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    have hgy := (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    rw [hh, show (fun y => f y - g y) = f - g from rfl,
      (hfy.hasFDerivAt.sub hgy.hasFDerivAt).fderiv, sub_apply]
  have hdiff : rsclD2 f z a b - rsclD2 g z a b =
      fderiv ℝ (fun z' => fderiv ℝ h z' (rsclE b)) z (rsclE a) := by
    simp only [rsclD2]
    have hf1z := (hf1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
    have hg1z := (hg1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
    rw [heq.fderiv_eq, show (fun z' => fderiv ℝ f z' (rsclE b) - fderiv ℝ g z' (rsclE b)) =
      (fun z' => fderiv ℝ f z' (rsclE b)) - (fun z' => fderiv ℝ g z' (rsclE b)) from rfl,
      (hf1z.hasFDerivAt.sub hg1z.hasFDerivAt).fderiv,
      sub_apply]
  have hhd : ContDiffOn ℝ ∞ h U := hf.sub hg
  have hfd2 : ContDiffAt ℝ ∞ (fderiv ℝ h) z :=
    (hhd.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hz)
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fun z' => fderiv ℝ h z' (rsclE b)) z (rsclE a)‖
      ≤ ‖fderiv ℝ (fun z' => fderiv ℝ h z' (rsclE b)) z‖ *
          ‖(rsclE a : EuclideanSpace ℝ (Fin d))‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 1 (fun z' => fderiv ℝ h z' (rsclE b)) z‖ := by
      rw [thm1550RSJ_norm_rsclE, mul_one, norm_iteratedFDeriv_one]
    _ ≤ ‖(rsclE b : EuclideanSpace ℝ (Fin d))‖ * ‖iteratedFDeriv ℝ 1 (fderiv ℝ h) z‖ :=
      norm_iteratedFDeriv_clm_apply_const hfd2 (by exact_mod_cast le_top)
    _ = ‖iteratedFDeriv ℝ 2 h z‖ := by
      rw [thm1550RSJ_norm_rsclE, one_mul, norm_iteratedFDeriv_fderiv]

/-- **`C²` convergence gives uniform convergence of the coordinate jets**, when the limit is
smooth on an open `U ⊇ K` and the sequence is eventually smooth there. -/
theorem thm1550RSJ_tendstoUniformlyOn_jet {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hKU : K ⊆ U) {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hF : ∀ᶠ j in atTop, ContDiffOn ℝ ∞ (F j) U) (hconv : MapCPConvergenceOn K 2 F f) :
    TendstoUniformlyOn (fun j => rsclD1 (F j)) (rsclD1 f) atTop K ∧
      TendstoUniformlyOn (fun j => rsclD2 (F j)) (rsclD2 f) atTop K := by
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop k0, hF] with j hj hFj z hz
    refine (dist_pi_lt_iff hε).2 fun a => ?_
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt ((thm1550RSJ_abs_d1_sub_le hU hFj hf (hKU hz) a).trans
      (hk0 j hj 1 (by norm_num) z hz)) (half_lt_self hε)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop k0, hF] with j hj hFj z hz
    refine (dist_pi_lt_iff hε).2 fun a => (dist_pi_lt_iff hε).2 fun b => ?_
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt ((thm1550RSJ_abs_d2_sub_le hU hFj hf (hKU hz) a b).trans
      (hk0 j hj 2 le_rfl z hz)) (half_lt_self hε)

end Generic

/-! ## The splitting maps are eventually smooth at a fixed negative time -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Band smoothness.** For `s < 0` and tolerances `εᵢ → 0`, eventually along any sequence
`ζ → ∞` of rows, `T + s` lies in the splitting band `[T - ε⁻¹, T - ε]`, so the slice
`y_{ζ j}(T + s)` of a strong splitting map is smooth. -/
theorem thm1550RSJ_eventually_splitting_contMDiff {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {k : ℕ}
    {y : ∀ i, Fin k → ℝ → (Z i).M → ℝ}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i))
    {ζ : ℕ → ℕ} (hζ : Tendsto ζ atTop atTop) {s : ℝ} (hs0 : s < 0) (l : Fin k) :
    ∀ᶠ j in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (ζ j) l ((Z (ζ j)).T + s)) := by
  obtain ⟨e₀, he₀, hes, he₁, -⟩ := thm1550KWT_exists_band (show s - 1 < s by linarith) hs0
    one_pos
  have hlimX : Tendsto (fun j => (Z (ζ j)).tolerance) atTop (𝓝 0) := hlim.comp hζ
  filter_upwards [hlimX.eventually (ge_mem_nhds he₀.1)] with j htol
  have hpos := (Z (ζ j)).tolerance_mem.1
  have hinv : e₀⁻¹ ≤ (Z (ζ j)).tolerance⁻¹ := inv_anti₀ hpos htol
  have hb0 : splittingStart (Z (ζ j)).T (Z (ζ j)).tolerance 1 ≤ (Z (ζ j)).T + s := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hbe : (Z (ζ j)).T + s ≤ splittingEnd (Z (ζ j)).T (Z (ζ j)).tolerance 1 := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  exact splitting_component_contMDiff ((hy (ζ j)).smooth l) ⟨hb0, hbe⟩

/-! ## The child -/

/-- **Row child (extraction, `C²` of the splitting maps), proved.** -/
theorem thm1550RowSliceChartSplitJet {k : ℕ} : Thm1550RowSliceChartSplitJetStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M _ hS hI hIn hcompat D ξ hξ yinf hconv c s hs hpts l c' hc'
    K hKt hK
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨tendstoUniformlyOn_empty, tendstoUniformlyOn_empty⟩
  have hs0 : s < 0 := (hpts (c'.symm z₀)).2.2
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hK'c : IsCompact (c'.symm '' K) := hK.image_of_continuousOn (c'.continuousOn_symm.mono hKt)
  obtain ⟨V, hVo, hK'V, hev⟩ :=
    thm1550RTR_eventually_embedding D c hs (fun q => hstar (hpts q)) hK'c
  set U := c'.target ∩ c'.symm ⁻¹' V
  have hUo : IsOpen U := c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hVo
  have hKU : K ⊆ U := fun z hz => ⟨hKt hz, hK'V ⟨z, hz, rfl⟩⟩
  have hyl : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun p => yinf l (c.toSpaceTime (p, ⟨s, hs⟩))) :=
    (hconv.2 c s hs hpts).1 l
  have hf : ContDiffOn ℝ ∞ (fun z => yinf l (c.toSpaceTime (c'.symm z, ⟨s, hs⟩))) U :=
    (contMDiffOn_iff_contDiffOn.1 (hyl.comp_contMDiffOn hcs)).mono inter_subset_left
  have hξt := hξ.tendsto_atTop
  have hF : ∀ᶠ j in atTop, ContDiffOn ℝ ∞ (rsclRowY D y (ξ j) l c hs c') U := by
    filter_upwards [hξt.eventually hev, thm1550RSJ_eventually_splitting_contMDiff hlim hy
      (hZ.1.comp hξ).tendsto_atTop hs0 l] with j ⟨hsm, _, _, _⟩ hyP
    have hχ : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (thm1550SliceMap D (ξ j) c hs ∘ c'.symm) U :=
      hsm.comp (hcs.mono inter_subset_left) fun _ hz => hz.2
    exact contMDiffOn_iff_contDiffOn.1 (hyP.comp_contMDiffOn hχ)
  exact thm1550RSJ_tendstoUniformlyOn_jet (F := fun j => rsclRowY D y (ξ j) l c hs c') hUo hKU
    hf hF ((hconv.2 c s hs hpts).2 l c' hc' K hK hKt 2)

end RicciFlow.Bamler.Structure
