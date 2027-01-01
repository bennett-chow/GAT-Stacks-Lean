/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreGramPoleProof
import RicciFlow.Bamler.Structure.CentredFlatCoreHessianDecayProof
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof
import RicciFlow.Analysis.Calculus.SliceTimeShift

/-! # The three `L²` children of the flat core from one space-time chart child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7135), with `Prop_properties_splitting_map` and
`Lem_splitting_map_HE_control_beyond` (line 6454).

The one new child is `CentredSplittingChartL2DecayStatement`: in centred charts in which the
metrics converge to the Euclidean metric on the two-sided window `[zᵢ - 1/8, zᵢ + 1/8]`, for
every `η > 0` and every radius `R`, the space-time Lebesgue `L²` norms over
`[-1/8, -η] × B(0, R)` of

* the spatial chart Hessian `D²ₓ Yⱼ(zᵢ + σ, χᵢ x)`, and
* the Euclidean Gram error `⟪∇ₓ Yⱼ, ∇ₓ Yₖ⟫ - δⱼₖ`

tend to `0`. Three open children are proved over it, the joint jet bounds (C1a), the forward
flat extension (`ForwardFlatChartsStatement`) and, for the pole, the past flat limit charts
(A1) and the Euclidean heat defect (C1c):

* `CentredPastSliceHessianL2DecayStatement` (`centredPastSliceHessianL2Decay_of_splittingL2`);
* `CentredPastSliceGramL2DecayStatement` (`centredPastSliceGramL2Decay_of_splittingL2`);
* `CentredPolePastLaplacianDecayStatement` (`centredPolePastLaplacianDecay_of_splittingL2`).

The generic step (`eventually_norm_le_of_lintegral_sq_thick`): space-time `L²` decay on an open
set `W` and a uniform Lipschitz bound there give uniform decay on every `K` whose
`ρ₀`-neighbourhood lies in `W`. The Lipschitz bounds of the spatial Hessian and of the Gram
entries come from the joint jet bounds (C1a). For the pole, `ΔY(pᵢ, zᵢ + σ) = ∂_σ Y(σ, 0)` in
the chart (`χᵢ 0 = pᵢ` and the heat equation), and C1c compares `∂_σ Y` with the Euclidean
trace of the spatial Hessian; along a subsequence the charts are supplied by A1, and the
subsequence principle concludes.

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or kernel-continuity input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

namespace RicciFlow.Analysis

/-- Natural numbers are below `∞` as smoothness exponents. -/
theorem natCast_lt_infty_smooth (m : ℕ) : (m : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast ENat.natCast_lt_top m

section Thick

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Local `L²` decay plus a Lipschitz bound give uniform decay on a thickened set.** If
`fᵢ` is eventually differentiable on `W` with `‖Dfᵢ‖ ≤ L` there, `∫_W ‖fᵢ‖² → 0`, and the
`ρ₀`-ball around every point of `K` lies in `W`, then eventually `‖fᵢ‖ ≤ ε` on `K`. -/
theorem eventually_norm_le_of_lintegral_sq_thick (μ : Measure V) [μ.IsAddHaarMeasure]
    {f : ℕ → V → F} {W K : Set V} {ρ₀ L : ℝ} (hρ₀ : 0 < ρ₀)
    (hKW : ∀ x ∈ K, ball x ρ₀ ⊆ W)
    (hdiff : ∀ᶠ i in atTop, ∀ q ∈ W, DifferentiableAt ℝ (f i) q)
    (hb : ∀ᶠ i in atTop, ∀ q ∈ W, ‖fderiv ℝ (f i) q‖ ≤ L)
    (hL2 : Tendsto (fun i => ∫⁻ q in W, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ K, ‖f i x‖ ≤ ε := by
  set ρ := min ρ₀ (ε / (2 * (|L| + 1))) with hρdef
  have hL1 : 0 < |L| + 1 := by positivity
  have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
  set c : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) ^ 2) * μ (ball (0 : V) ρ) with hcdef
  have hc : 0 < c := by
    refine ENNReal.mul_pos ?_ (measure_ball_pos μ (0 : V) hρ).ne'
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  filter_upwards [hL2.eventually (gt_mem_nhds hc), hb, hdiff] with i hi hLi hdi x hx
  by_contra hcon
  rw [not_le] at hcon
  have hsub : ball x ρ ⊆ W := (ball_subset_ball (min_le_left _ _)).trans (hKW x hx)
  have hlow : ∀ y ∈ ball x ρ, ENNReal.ofReal ((ε / 2) ^ 2) ≤ ENNReal.ofReal (‖f i y‖ ^ 2) := by
    intro y hy
    have hmv := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdi z (hsub hz)) (fun z hz => hLi z (hsub hz)) (mem_ball_self hρ) hy
    have hyx : ‖y - x‖ < ε / (2 * (|L| + 1)) :=
      (mem_ball_iff_norm.1 hy).trans_le (min_le_right _ _)
    have hLy : L * ‖y - x‖ ≤ ε / 2 := by
      calc L * ‖y - x‖ ≤ (|L| + 1) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (norm_nonneg _)
        _ ≤ (|L| + 1) * (ε / (2 * (|L| + 1))) :=
            mul_le_mul_of_nonneg_left hyx.le hL1.le
        _ = ε / 2 := by field_simp
    have hfy : ε / 2 ≤ ‖f i y‖ := by
      have h1 : ‖f i x‖ ≤ ‖f i y‖ + ‖f i y - f i x‖ := by
        have := norm_sub_le (f i y) (f i y - f i x)
        simpa using this
      linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hfy 2)
  have hge : c ≤ ∫⁻ q in W, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ := by
    calc c = ∫⁻ _ in ball x ρ, ENNReal.ofReal ((ε / 2) ^ 2) ∂μ := by
          rw [setLIntegral_const, Measure.addHaar_ball_center μ x ρ, hcdef]
      _ ≤ ∫⁻ q in ball x ρ, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ :=
          lintegral_mono_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet hlow)
      _ ≤ ∫⁻ q in W, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ := lintegral_mono_set hsub
  exact absurd hi (not_lt.2 hge)

end Thick

section Uniform

variable {V F : Type*} [MeasurableSpace V] [NormedAddCommGroup F]

/-- **Uniform decay on a set of finite measure gives `L²` decay.** -/
theorem tendsto_setLIntegral_sq_of_eventually_le (μ : Measure V) {S : Set V}
    (hSm : MeasurableSet S) (hS : μ S ≠ ⊤) {f : ℕ → V → F}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ S, ‖f i x‖ ≤ ε) :
    Tendsto (fun i => ∫⁻ x in S, ENNReal.ofReal (‖f i x‖ ^ 2) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨r, -, hr0, hre⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  set m : ℝ := (μ S).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hμS : μ S = ENNReal.ofReal m := (ENNReal.ofReal_toReal hS).symm
  set ε : ℝ := min 1 (r / (m + 1)) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε0 : 0 ≤ ε := hε.le
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεr : ε ≤ r / (m + 1) := min_le_right _ _
  have hkey : ε ^ 2 * m ≤ r := by
    have h1 : ε ^ 2 ≤ ε := by nlinarith
    have h2 : ε * (m + 1) ≤ r := by
      have := mul_le_mul_of_nonneg_right hεr (by positivity : (0 : ℝ) ≤ m + 1)
      rwa [div_mul_cancel₀ _ (by positivity : (m + 1 : ℝ) ≠ 0)] at this
    nlinarith [mul_le_mul_of_nonneg_right h1 hm0]
  filter_upwards [h ε hε] with i hi
  calc ∫⁻ x in S, ENNReal.ofReal (‖f i x‖ ^ 2) ∂μ ≤ ∫⁻ _ in S, ENNReal.ofReal (ε ^ 2) ∂μ :=
        lintegral_mono_ae (ae_restrict_of_forall_mem hSm fun x hx =>
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hi x hx) 2))
    _ = ENNReal.ofReal (ε ^ 2 * m) := by
        rw [setLIntegral_const, hμS, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hkey
    _ ≤ e := hre.le

end Uniform

section Spatial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The spatial part `D²ₓ F(σ, x)` of the second derivative of a function of `(σ, x)`. -/
def spatialHessian (F : ℝ × V → ℝ) (q : ℝ × V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  (iteratedFDeriv ℝ 2 F q).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ V

/-- **The spatial Hessian is Lipschitz with the third joint derivative.** -/
theorem spatialHessian_fderiv_le {F : ℝ × V → ℝ} {q : ℝ × V} (hF : ContDiffAt ℝ ∞ F q) :
    DifferentiableAt ℝ (spatialHessian F) q ∧
      ‖fderiv ℝ (spatialHessian F) q‖ ≤ ‖iteratedFDeriv ℝ 3 F q‖ := by
  set Ψ := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ)
    (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ ℝ V) with hΨ
  have hΨn : ‖Ψ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
    rw [hΨ, ContinuousMultilinearMap.compContinuousLinearMapL_apply, one_mul]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Calculus.norm_inr_le_one
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) q :=
    hF.differentiableAt_iteratedFDeriv (m := 2) (natCast_lt_infty_smooth 2)
  have hfun : spatialHessian F = fun q => Ψ (iteratedFDeriv ℝ 2 F q) := rfl
  have hH : HasFDerivAt (spatialHessian F) (Ψ.comp (fderiv ℝ (iteratedFDeriv ℝ 2 F) q)) q := by
    rw [hfun]
    exact Ψ.hasFDerivAt.comp q hd.hasFDerivAt
  refine ⟨hH.differentiableAt, ?_⟩
  rw [hH.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hΨn).trans ?_
  rw [norm_fderiv_iteratedFDeriv]

end Spatial

section SpatialGram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The spatial gradient `∇ₓ F(σ, x)` of a function of `(σ, x)`. -/
def spatialGradient (F : ℝ × V → ℝ) (q : ℝ × V) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ V))

/-- The gradient of a slice is the spatial gradient. -/
theorem gradient_slice_eq {F : ℝ × V → ℝ} {σ : ℝ} {x : V}
    (hF : DifferentiableAt ℝ F (σ, x)) :
    gradient (fun x' => F (σ, x')) x = spatialGradient F (σ, x) := by
  have h := hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right σ x)
  simp only [gradient, spatialGradient]
  rw [show (fun x' => F (σ, x')) = F ∘ fun x' => (σ, x') from rfl, h.fderiv]

/-- **The derivative of a spatial Gram entry.** -/
theorem spatialGram_fderiv_le {u v : ℝ × V → ℝ} {q : ℝ × V} (c : ℝ)
    (hu : ContDiffAt ℝ 2 u q) (hv : ContDiffAt ℝ 2 v q) :
    DifferentiableAt ℝ (fun q => inner ℝ (spatialGradient u q) (spatialGradient v q) - c) q ∧
    ‖fderiv ℝ (fun q => inner ℝ (spatialGradient u q) (spatialGradient v q) - c) q‖ ≤
      ‖iteratedFDeriv ℝ 1 u q‖ * ‖iteratedFDeriv ℝ 2 v q‖ +
        ‖iteratedFDeriv ℝ 2 u q‖ * ‖iteratedFDeriv ℝ 1 v q‖ := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ (fderiv ℝ v) q :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let G : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P : ((ℝ × V) →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (ℝ × V) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ V)
  have hGP : ∀ φ, ‖(G.comp P) φ‖ ≤ ‖φ‖ := fun φ => by
    change ‖(InnerProductSpace.toDual ℝ V).symm (φ.comp (ContinuousLinearMap.inr ℝ ℝ V))‖ ≤ ‖φ‖
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) Calculus.norm_inr_le_one)
  have hGPn : ‖G.comp P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
      rw [one_mul]
      exact hGP φ
  have hgu : HasFDerivAt (spatialGradient u) ((G.comp P).comp (fderiv ℝ (fderiv ℝ u) q)) q :=
    (G.comp P).hasFDerivAt.comp q hdu.hasFDerivAt
  have hgv : HasFDerivAt (spatialGradient v) ((G.comp P).comp (fderiv ℝ (fderiv ℝ v) q)) q :=
    (G.comp P).hasFDerivAt.comp q hdv.hasFDerivAt
  have hin := (hgu.inner ℝ hgv).sub_const c
  have hD2 : ∀ w : ℝ × V → ℝ, ‖fderiv ℝ (fderiv ℝ w) q‖ = ‖iteratedFDeriv ℝ 2 w q‖ := by
    intro w
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hcu : ‖(G.comp P).comp (fderiv ℝ (fderiv ℝ u) q)‖ ≤ ‖iteratedFDeriv ℝ 2 u q‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hGPn).trans (hD2 u).le)
  have hcv : ‖(G.comp P).comp (fderiv ℝ (fderiv ℝ v) q)‖ ≤ ‖iteratedFDeriv ℝ 2 v q‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hGPn).trans (hD2 v).le)
  have hsu : ‖spatialGradient u q‖ ≤ ‖iteratedFDeriv ℝ 1 u q‖ := by
    rw [norm_iteratedFDeriv_one]
    exact hGP (fderiv ℝ u q)
  have hsv : ‖spatialGradient v q‖ ≤ ‖iteratedFDeriv ℝ 1 v q‖ := by
    rw [norm_iteratedFDeriv_one]
    exact hGP (fderiv ℝ v q)
  refine ⟨hin.differentiableAt, ?_⟩
  rw [hin.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  dsimp only
  have hXw : ‖((G.comp P).comp (fderiv ℝ (fderiv ℝ v) q)) w‖ ≤
      ‖iteratedFDeriv ℝ 2 v q‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hcv (norm_nonneg _))
  have hYw : ‖((G.comp P).comp (fderiv ℝ (fderiv ℝ u) q)) w‖ ≤
      ‖iteratedFDeriv ℝ 2 u q‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hcu (norm_nonneg _))
  calc _ ≤ ‖spatialGradient u q‖ * ‖((G.comp P).comp (fderiv ℝ (fderiv ℝ v) q)) w‖ +
        ‖((G.comp P).comp (fderiv ℝ (fderiv ℝ u) q)) w‖ * ‖spatialGradient v q‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖iteratedFDeriv ℝ 1 u q‖ * (‖iteratedFDeriv ℝ 2 v q‖ * ‖w‖) +
        ‖iteratedFDeriv ℝ 2 u q‖ * ‖w‖ * ‖iteratedFDeriv ℝ 1 v q‖ := by gcongr
    _ = _ := by ring

end SpatialGram

section Window

/-- **Uniform decay of the spatial Hessian from space-time `L²` decay** (joint `C³` bounds). -/
theorem eventually_spatialHessian_le {F : ℕ → ℝ × E4 → ℝ} {O Q W K S : Set (ℝ × E4)}
    {ρ₀ C : ℝ} (hO : IsOpen O) (hWO : W ⊆ O) (hWQ : W ⊆ Q) (hWm : MeasurableSet W)
    (hWS : W ⊆ S) (hρ₀ : 0 < ρ₀) (hKW : ∀ x ∈ K, ball x ρ₀ ⊆ W)
    (hsm : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) O)
    (hC : ∀ᶠ i in atTop, ∀ q ∈ Q, ‖iteratedFDeriv ℝ 3 (F i) q‖ ≤ C)
    (hL2 : Tendsto (fun i => ∫⁻ q in S,
      ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (fun x => F i (q.1, x)) q.2‖ ^ 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ q ∈ K, ‖spatialHessian (F i) q‖ ≤ ε := by
  have : (volume : Measure (ℝ × E4)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hat : ∀ᶠ i in atTop, ∀ q ∈ W, ContDiffAt ℝ ∞ (F i) q := by
    filter_upwards [hsm] with i hi q hq
    exact hi.contDiffAt (hO.mem_nhds (hWO hq))
  refine eventually_norm_le_of_lintegral_sq_thick volume (L := C) hρ₀ hKW ?_ ?_ ?_ hε
  · filter_upwards [hat] with i hi q hq
    exact (spatialHessian_fderiv_le (hi q hq)).1
  · filter_upwards [hat, hC] with i hi hCi q hq
    exact (spatialHessian_fderiv_le (hi q hq)).2.trans (hCi q (hWQ hq))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hat] with i hi
    calc ∫⁻ q in W, ENNReal.ofReal (‖spatialHessian (F i) q‖ ^ 2)
        = ∫⁻ q in W, ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (fun x => F i (q.1, x)) q.2‖ ^ 2) := by
          refine setLIntegral_congr_fun hWm fun q hq => ?_
          rw [Calculus.iteratedFDeriv_slice_eq (F i) q.1 q.2 2
            ((hi q hq).of_le (natCast_lt_infty_smooth 2).le)]
          rfl
      _ ≤ _ := lintegral_mono_set hWS

/-- **Uniform decay of a spatial Gram entry from space-time `L²` decay** (joint `C²`
bounds). -/
theorem eventually_spatialGram_le {u v : ℕ → ℝ × E4 → ℝ} {O Q W K S : Set (ℝ × E4)}
    {ρ₀ C : ℝ} (c : ℝ) (hO : IsOpen O) (hWO : W ⊆ O) (hWQ : W ⊆ Q) (hWm : MeasurableSet W)
    (hWS : W ⊆ S) (hρ₀ : 0 < ρ₀) (hKW : ∀ x ∈ K, ball x ρ₀ ⊆ W)
    (hu : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (u i) O) (hv : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (v i) O)
    (hb : ∀ᶠ i in atTop, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ 1 (u i) q‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (u i) q‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 1 (v i) q‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (v i) q‖ ≤ C)
    (hL2 : Tendsto (fun i => ∫⁻ q in S, ENNReal.ofReal ((inner ℝ
      (gradient (fun x => u i (q.1, x)) q.2) (gradient (fun x => v i (q.1, x)) q.2) - c) ^ 2))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ q ∈ K,
      |inner ℝ (spatialGradient (u i) q) (spatialGradient (v i) q) - c| ≤ ε := by
  have : (volume : Measure (ℝ × E4)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hat : ∀ᶠ i in atTop, ∀ q ∈ W, ContDiffAt ℝ 2 (u i) q ∧ ContDiffAt ℝ 2 (v i) q := by
    filter_upwards [hu, hv] with i hui hvi q hq
    exact ⟨(hui.contDiffAt (hO.mem_nhds (hWO hq))).of_le (by simp),
      (hvi.contDiffAt (hO.mem_nhds (hWO hq))).of_le (by simp)⟩
  have key := eventually_norm_le_of_lintegral_sq_thick volume (L := C * C + C * C) hρ₀ hKW
    (f := fun i q => inner ℝ (spatialGradient (u i) q) (spatialGradient (v i) q) - c) ?_ ?_ ?_ hε
  · filter_upwards [key] with i hi q hq
    simpa only [Real.norm_eq_abs] using hi q hq
  · filter_upwards [hat] with i hi q hq
    exact (spatialGram_fderiv_le c (hi q hq).1 (hi q hq).2).1
  · filter_upwards [hat, hb] with i hi hbi q hq
    obtain ⟨b1u, b2u, b1v, b2v⟩ := hbi q (hWQ hq)
    have hC : 0 ≤ C := (norm_nonneg _).trans b1u
    refine (spatialGram_fderiv_le c (hi q hq).1 (hi q hq).2).2.trans ?_
    exact add_le_add (mul_le_mul b1u b2v (norm_nonneg _) hC)
      (mul_le_mul b2u b1v (norm_nonneg _) hC)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hat] with i hi
    calc ∫⁻ q in W, ENNReal.ofReal
          (‖inner ℝ (spatialGradient (u i) q) (spatialGradient (v i) q) - c‖ ^ 2)
        = ∫⁻ q in W, ENNReal.ofReal ((inner ℝ (gradient (fun x => u i (q.1, x)) q.2)
            (gradient (fun x => v i (q.1, x)) q.2) - c) ^ 2) := by
          refine setLIntegral_congr_fun hWm fun q hq => ?_
          rw [gradient_slice_eq ((hi q hq).1.differentiableAt (by norm_num)),
            gradient_slice_eq ((hi q hq).2.differentiableAt (by norm_num)),
            Real.norm_eq_abs, sq_abs]
      _ ≤ _ := lintegral_mono_set hWS

/-- Membership in a ball of `ℝ × V`. -/
theorem abs_norm_lt_of_mem_ball_prod {x y : ℝ × E4} {ρ : ℝ} (h : y ∈ ball x ρ) :
    |y.1 - x.1| < ρ ∧ ‖y.2 - x.2‖ < ρ := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at h
  exact h

end Window

end RicciFlow.Analysis

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open RicciFlow.Analysis

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The one child: space-time chart `L²` decay of the splitting Hessian and Gram error**
(`Prop_properties_splitting_map`, TeX lines 7128–7135). Same row hypotheses as the flat-core
children; centred charts with flat convergence on the two-sided window `[-1/8, 1/8]`. For
every `η > 0`, radius `R` and `j, k`, with `Yᵢ(σ, x) = Bᵢ (yᵢ - yᵢ(pᵢ, zᵢ))(zᵢ + σ, χᵢ x)`,
the integrals over `[-1/8, -η] × B(0, R)` (Lebesgue measure) of `‖D²ₓ Yⱼ‖²` and of
`(⟪∇ₓ Yⱼ, ∇ₓ Yₖ⟫ - δⱼₖ)²` (Euclidean chart derivatives in `x`) tend to `0`.

*Why true.* (Units `r = 1`.) `Yᵢ` is a strong `(2, δᵢ, 1)`-splitting map at `(pᵢ, zᵢ)`, so
`∫∫ |⟨∇Yⱼ, ∇Yₖ⟩ - δⱼₖ| dν dt ≤ δᵢ` and, by `Prop_properties_splitting_map`,
`∫∫ |∇²Yⱼ|² dν dt ≤ C δᵢ`, over `[zᵢ - δᵢ⁻¹, zᵢ - δᵢ] ⊇ [zᵢ - 1/8, zᵢ - η]` once `δᵢ ≤ η`.
On the chart images `χᵢ(B̄(0, R))` at times `zᵢ + σ`, `σ ∈ [-1/8, -η]`, the conjugate kernel
based at `(pᵢ, zᵢ)` is bounded below by `c(A, η, R) > 0` (entropy `≥ -A`, `r_Rm(pᵢ, zᵢ) ≥ 1`,
Gaussian lower bound near an `H`-centre) and the chart Jacobians are bounded (flat
convergence; `eventually_volume_chartImage_le`). Hence `∇²Yⱼ → 0` in chart `L²`, and the Gram
error `→ 0` in chart `L¹`, hence in `L²` since `∇Y` is bounded (C1a). The chart Hessian is
`∇²Y + Γ * ∂Y` with `Γ → 0` uniformly and `∂Y` bounded; the Euclidean Gram differs from the
`g`-Gram by `(gᵃᵇ - δᵃᵇ) ∂Y ∂Y → 0` uniformly.

*Strictly smaller.* Integral statements on a past window only; no pointwise statement, no
pole and no time derivative. -/
def CentredSplittingChartL2DecayStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (1 / 8) →
    ∀ (η R : ℝ), 0 < η → ∀ j k : Fin 2,
      Tendsto (fun i => ∫⁻ q in Icc (-1 / 8 : ℝ) (-η) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 4)) R,
        ENNReal.ofReal (‖iteratedFDeriv ℝ 2
          (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2‖ ^ 2))
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ q in Icc (-1 / 8 : ℝ) (-η) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 4)) R,
        ENNReal.ofReal ((inner ℝ
          (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2)
          (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i k (q.1, x)) q.2) -
            (if j = k then 1 else 0)) ^ 2)) atTop (𝓝 0)

/-! ## The past slice: Hessian and Gram -/

/-- The window `(-3/32, -1/32) × B(0, N + 1)` lies in the smooth window of C1a. -/
theorem pastWindow_subset_smooth (N : ℕ) :
    Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ ball (0 : E4) (N + 1) ⊆
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : E4) (N + 2) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  rw [mem_ball_zero_iff] at hx ⊢
  linarith

/-- The window `(-3/32, -1/32) × B(0, N + 1)` lies in the bound window of C1a. -/
theorem pastWindow_subset_bound (N : ℕ) :
    Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ ball (0 : E4) (N + 1) ⊆
      Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ closedBall (0 : E4) (N + 1) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ball_subset_closedBall hx⟩

/-- The window `(-3/32, -1/32) × B(0, N + 1)` lies in the child's window. -/
theorem pastWindow_subset_child (N : ℕ) :
    Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ ball (0 : E4) (N + 1) ⊆
      Icc (-1 / 8 : ℝ) (-(1 / 32)) ×ˢ ball (0 : E4) (N + 1) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hx⟩

/-- The `1/32`-neighbourhood of `{-1/16} × B̄(0, R)` lies in the window when `R ≤ N`. -/
theorem pastSlice_ball_subset {R : ℝ} {N : ℕ} (hRN : R ≤ N) :
    ∀ x ∈ ({-1 / 16} : Set ℝ) ×ˢ closedBall (0 : E4) R,
      ball x (1 / 32) ⊆ Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ ball (0 : E4) (N + 1) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩ ⟨s', x'⟩ hy
  obtain ⟨h1, h2⟩ := abs_norm_lt_of_mem_ball_prod hy
  have hs' : s = -1 / 16 := hs
  rw [hs'] at h1
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_ball_zero_iff]
  have hx' := mem_closedBall_zero_iff.1 hx
  have := norm_sub_norm_le x' x
  linarith

/-- The past chart coordinate is the slice `σ = -1/16` of the forward chart coordinate. -/
theorem pastChartCoord_eq_forward {X : ℕ → ClosedUnitRicciSource.{u} E}
    (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ) (χ : ∀ i, E4 → (X (φ i)).data.M) (i : ℕ) (j : Fin 2) :
    pastChartCoord B y T p φ χ i j = fun x => forwardChartCoord B y T p φ χ i j (-1 / 16, x) := by
  funext x
  have e : T (φ i) - 1 / 16 = T (φ i) + -1 / 16 := by ring
  simp only [pastChartCoord, forwardChartCoord]
  rw [e]

/-- **`CentredPastSliceHessianL2DecayStatement` over the one child.** The forward flat
extension gives the two-sided window; the child on `[-1/8, -1/32] × B(0, N + 1)` and the third
joint derivative bound of C1a give uniform decay of the spatial Hessian on
`{-1/16} × B̄(0, R)` (`eventually_spatialHessian_le`), hence `L²` decay on `B(0, R)`. -/
theorem centredPastSliceHessianL2Decay_of_splittingL2
    (hFF : ForwardFlatChartsStatement.{u} E) (hJ : CentredForwardJointJetBoundsStatement.{u} E)
    (hC : CentredSplittingChartL2DecayStatement.{u} E) :
    CentredPastSliceHessianL2DecayStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat R j
  have hT : ∀ i, splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 :=
    fun i => splittingStart_le_sub_hundred (h1 i) (h3 i)
  have hreg3 : ∀ i, Icc ((z (φ i)).time - 3) ((z (φ i)).time + 3) ⊆
      (X (φ i)).domain.regular :=
    fun i s hs => h6 (φ i) ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  have hflat2 := (hFF hdim (fun i => X (φ i)) (fun i => (z (φ i)).time) (fun i => p (φ i)) U χ
    hreg3 hreg hflat).1
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2
  have hC' := hC hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2
  set N : ℕ := ⌈R⌉₊ with hNdef
  have hRN : R ≤ N := Nat.le_ceil R
  obtain ⟨hsm, hbd⟩ := hJ' N j
  obtain ⟨C3, hC3⟩ := hbd 3
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E4) R,
      ‖iteratedFDeriv ℝ 2 (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x‖ ≤ ε := by
    intro ε hε
    have hU := eventually_spatialHessian_le
      (F := fun i => forwardChartCoord B y (fun i => (z i).time) p φ χ i j)
      (isOpen_Ioo.prod isOpen_ball) (pastWindow_subset_smooth N) (pastWindow_subset_bound N)
      (measurableSet_Ioo.prod measurableSet_ball) (pastWindow_subset_child N)
      (by norm_num) (pastSlice_ball_subset hRN) hsm hC3
      (hC' (1 / 32) (N + 1) (by norm_num) j j).1 hε
    filter_upwards [hU, hsm] with i hi hsi x hx
    have hxO : ((-1 / 16 : ℝ), x) ∈ Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : E4) (N + 2) := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [mem_ball_zero_iff] at hx ⊢
      linarith
    have hCD := hsi.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hxO)
    rw [pastChartCoord_eq_forward, Calculus.iteratedFDeriv_slice_eq _ _ _ 2
      (hCD.of_le (natCast_lt_infty_smooth 2).le)]
    exact hi _ ⟨rfl, ball_subset_closedBall hx⟩
  exact tendsto_setLIntegral_sq_of_eventually_le volume measurableSet_ball
    measure_ball_lt_top.ne
    (f := fun i x => iteratedFDeriv ℝ 2 (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x)
    hunif

/-- **`CentredPastSliceGramL2DecayStatement` over the one child.** As for the Hessian, with
the first and second joint derivative bounds of C1a controlling the derivative of the spatial
Gram entries (`eventually_spatialGram_le`). -/
theorem centredPastSliceGramL2Decay_of_splittingL2
    (hFF : ForwardFlatChartsStatement.{u} E) (hJ : CentredForwardJointJetBoundsStatement.{u} E)
    (hC : CentredSplittingChartL2DecayStatement.{u} E) :
    CentredPastSliceGramL2DecayStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat R j k
  have hT : ∀ i, splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 :=
    fun i => splittingStart_le_sub_hundred (h1 i) (h3 i)
  have hreg3 : ∀ i, Icc ((z (φ i)).time - 3) ((z (φ i)).time + 3) ⊆
      (X (φ i)).domain.regular :=
    fun i s hs => h6 (φ i) ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  have hflat2 := (hFF hdim (fun i => X (φ i)) (fun i => (z (φ i)).time) (fun i => p (φ i)) U χ
    hreg3 hreg hflat).1
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2
  have hC' := hC hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2
  set N : ℕ := ⌈R⌉₊ with hNdef
  have hRN : R ≤ N := Nat.le_ceil R
  obtain ⟨hsj, hbj⟩ := hJ' N j
  obtain ⟨hsk, hbk⟩ := hJ' N k
  obtain ⟨C1j, hC1j⟩ := hbj 1
  obtain ⟨C2j, hC2j⟩ := hbj 2
  obtain ⟨C1k, hC1k⟩ := hbk 1
  obtain ⟨C2k, hC2k⟩ := hbk 2
  set C := max (max C1j C2j) (max C1k C2k) with hCdef
  have hb : ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ closedBall (0 : E4) (N + 1),
      ‖iteratedFDeriv ℝ 1 (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) q‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) q‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 1 (forwardChartCoord B y (fun i => (z i).time) p φ χ i k) q‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (forwardChartCoord B y (fun i => (z i).time) p φ χ i k) q‖ ≤ C := by
    filter_upwards [hC1j, hC2j, hC1k, hC2k] with i a b c d q hq
    exact ⟨(a q hq).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (b q hq).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (c q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (d q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E4) R,
      ‖inner ℝ (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x)
        (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i k) x) -
          (if j = k then 1 else 0)‖ ≤ ε := by
    intro ε hε
    have hU := eventually_spatialGram_le (if j = k then 1 else 0)
      (u := fun i => forwardChartCoord B y (fun i => (z i).time) p φ χ i j)
      (v := fun i => forwardChartCoord B y (fun i => (z i).time) p φ χ i k)
      (isOpen_Ioo.prod isOpen_ball) (pastWindow_subset_smooth N) (pastWindow_subset_bound N)
      (measurableSet_Ioo.prod measurableSet_ball) (pastWindow_subset_child N)
      (by norm_num) (pastSlice_ball_subset hRN) hsj hsk hb
      (hC' (1 / 32) (N + 1) (by norm_num) j k).2 hε
    filter_upwards [hU, hsj, hsk] with i hi hsji hski x hx
    have hxO : ((-1 / 16 : ℝ), x) ∈ Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : E4) (N + 2) := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [mem_ball_zero_iff] at hx ⊢
      linarith
    have hDj := (hsji.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hxO)).differentiableAt
      (by simp)
    have hDk := (hski.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hxO)).differentiableAt
      (by simp)
    rw [pastChartCoord_eq_forward, pastChartCoord_eq_forward, gradient_slice_eq hDj,
      gradient_slice_eq hDk, Real.norm_eq_abs]
    exact hi _ ⟨rfl, ball_subset_closedBall hx⟩
  have hL := tendsto_setLIntegral_sq_of_eventually_le volume measurableSet_ball
    measure_ball_lt_top.ne
    (f := fun i x => inner ℝ (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x)
      (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i k) x) -
        (if j = k then (1 : ℝ) else 0)) hunif
  simpa only [Real.norm_eq_abs, sq_abs] using hL

/-! ## The pole: the Laplacian along the worldline -/

/-- **The pole Laplacian decays along a chart subsequence.** Same row hypotheses; along any
subsequence `φ` with centred past flat charts, for `η, ε > 0`, eventually
`|ΔYⱼ(pᵢ)| ≤ ε` on `[zᵢ - 1/16, zᵢ - η]`. In the chart, `ΔYⱼ(p, zᵢ + σ) = ∂_σ Yⱼ(σ, 0)`
(the heat equation and `χᵢ 0 = pᵢ`); C1c compares it with the Euclidean trace of the spatial
Hessian, which tends to `0` uniformly on `[-1/16, -η] × {0}` by the child and C1a. -/
theorem centredPoleLaplacian_eventually_of_charts
    (hFF : ForwardFlatChartsStatement.{u} E) (hJ : CentredForwardJointJetBoundsStatement.{u} E)
    (hHD : CentredForwardHeatDefectStatement.{u} E)
    (hC : CentredSplittingChartL2DecayStatement.{u} E)
    (hdim : Module.finrank ℝ E = 4) (hWA : WorkingAssumptionStatement.{u} E 2) (A : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h1 : ∀ i, 0 < δ i) (h2 : Tendsto δ atTop (𝓝 0)) (h3 : ∀ i, δ i ≤ 1 / 100)
    (h4 : Tendsto D atTop atTop) (h5 : ∀ i, (B i).det ≠ 0)
    (h6 : ∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆
      (X i).domain.regular)
    (h7 : ∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1)
    (h8 : ∀ i, (z i).time + 100 ≤ (X i).time)
    (h9 : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ))
    (h10 : ∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
        (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s)
    (h11 : ∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      (splittingStart (z i).time (δ i) 1) (z i).time (p i))
    (h12 : ∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time)
    (h13 : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1
      (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))))
    (h14 : ∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1
      (p i))
    (h15 : ∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M)
    (hreg : CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ)
    (hflat : FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8)
      (-1 / 16))
    (j : Fin 2) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc ((z (φ i)).time - 1 / 16) ((z (φ i)).time - η),
      |sliceLaplacian (X (φ i)).data.S.base.metric s
        (splittingLinearAction (B (φ i)) (poleShiftedCoordinates (y (φ i)) (z (φ i)).time
          (p (φ i))) j s) (p (φ i))| ≤ ε := by
  have hT : ∀ i, splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 :=
    fun i => splittingStart_le_sub_hundred (h1 i) (h3 i)
  have hreg3 : ∀ i, Icc ((z (φ i)).time - 3) ((z (φ i)).time + 3) ⊆
      (X (φ i)).domain.regular :=
    fun i s hs => h6 (φ i) ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  have hflat2 := (hFF hdim (fun i => X (φ i)) (fun i => (z (φ i)).time) (fun i => p (φ i)) U χ
    hreg3 hreg hflat).1
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2
  have hHD' := hHD hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2 0 (ε / 2) (by positivity)
  have hC' := hC hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2
  obtain ⟨hsm, hbd⟩ := hJ' 0 j
  obtain ⟨C3, hC3⟩ := hbd 3
  set η' : ℝ := min η (1 / 32) with hη'def
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 32 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  have hWO : Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ ball (0 : E4) 1 ⊆
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : E4) (((0 : ℕ) : ℝ) + 2) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [mem_ball_zero_iff] at hx ⊢
    push_cast
    linarith
  have hWQ : Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ ball (0 : E4) 1 ⊆
      Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ closedBall (0 : E4) (((0 : ℕ) : ℝ) + 1) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [mem_ball_zero_iff] at hx
    rw [mem_closedBall_zero_iff]
    push_cast
    linarith
  have hWS : Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ ball (0 : E4) 1 ⊆
      Icc (-1 / 8 : ℝ) (-(η' / 2)) ×ˢ ball (0 : E4) 1 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨⟨by linarith [hs.1], hs.2.le⟩, hx⟩
  have hKW : ∀ x ∈ Icc (-1 / 16 : ℝ) (-η') ×ˢ ({0} : Set E4),
      ball x (η' / 2) ⊆ Ioo (-3 / 32 : ℝ) (-(η' / 2)) ×ˢ ball (0 : E4) 1 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩ ⟨s', x'⟩ hy
    obtain ⟨hy1, hy2⟩ := abs_norm_lt_of_mem_ball_prod hy
    have hx' : x = 0 := hx
    have hs' : s ∈ Icc (-1 / 16 : ℝ) (-η') := hs
    rw [hx', sub_zero] at hy2
    obtain ⟨ha, hb⟩ := abs_lt.1 hy1
    refine ⟨⟨by linarith [hs'.1], by linarith [hs'.2]⟩, ?_⟩
    rw [mem_ball_zero_iff]
    linarith
  have hU := eventually_spatialHessian_le
    (F := fun i => forwardChartCoord B y (fun i => (z i).time) p φ χ i j)
    (isOpen_Ioo.prod isOpen_ball) hWO hWQ (measurableSet_Ioo.prod measurableSet_ball) hWS
    (by positivity) hKW hsm hC3 (hC' (η' / 2) 1 (by positivity) j j).1
    (ε := ε / 8) (by positivity)
  have hn : ∀ a : Fin 4, ‖EuclideanSpace.basisFun (Fin 4) ℝ a‖ = 1 :=
    fun a => (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 a
  filter_upwards [hU, hHD', hsm] with i hUi hHi hsi s hs
  have hσK : (s - (z (φ i)).time, (0 : E4)) ∈ Icc (-1 / 16 : ℝ) (-η') ×ˢ ({0} : Set E4) :=
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have hqO : (s - (z (φ i)).time, (0 : E4)) ∈
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : E4) (((0 : ℕ) : ℝ) + 2) :=
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩
  have hF := hsi.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hqO)
  -- the Laplacian at the pole is the time derivative in the chart
  have hband : s ∈ Ioo (splittingStart (z (φ i)).time (δ (φ i)) 1) ((z (φ i)).time + 1) :=
    ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  have hheat := (poleShifted_linearAction_smooth_heat (X (φ i)).data.S.base.metric
    (Icc (splittingStart (z (φ i)).time (δ (φ i)) 1) ((z (φ i)).time + 1)) (y (φ i)) (B (φ i))
    (z (φ i)).time (p (φ i)) (h9 (φ i)) (h10 (φ i))).2 j s (Ioo_subset_Icc_self hband) (p (φ i))
  have hA := hheat.hasDerivAt (Icc_mem_nhds hband.1 hband.2)
  have hA' : HasDerivAt (fun σ => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i))) j ((z (φ i)).time + σ)
        (p (φ i)))
      (sliceLaplacian (X (φ i)).data.S.base.metric s (splittingLinearAction (B (φ i))
        (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i))) j s) (p (φ i)))
      (s - (z (φ i)).time) := by
    refine HasDerivAt.comp_const_add (z (φ i)).time (s - (z (φ i)).time)
      (f := fun s => splittingLinearAction (B (φ i))
        (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i))) j s (p (φ i))) ?_
    rwa [show (z (φ i)).time + (s - (z (φ i)).time) = s by ring]
  have hB : HasDerivAt
      (fun σ => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (σ, (0 : E4)))
      (fderiv ℝ (forwardChartCoord B y (fun i => (z i).time) p φ χ i j)
        (s - (z (φ i)).time, 0) (1, 0)) (s - (z (φ i)).time) := by
    have hpath : HasDerivAt (fun σ : ℝ => (σ, (0 : E4))) ((1 : ℝ), (0 : E4))
        (s - (z (φ i)).time) :=
      (hasDerivAt_id' (s - (z (φ i)).time)).prodMk (hasDerivAt_const (s - (z (φ i)).time) (0 : E4))
    exact (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (s - (z (φ i)).time) hpath
  have hfun : (fun σ => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (σ, (0 : E4))) =
      fun σ => splittingLinearAction (B (φ i))
        (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i))) j ((z (φ i)).time + σ)
          (p (φ i)) := by
    funext σ
    simp only [forwardChartCoord, centredCoords]
    rw [(hreg.1 i).2.2]
  rw [hfun] at hB
  rw [← hB.unique hA']
  -- the heat defect and the spatial Hessian
  have hH1 := hHi (s - (z (φ i)).time, 0)
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_closedBall_self le_rfl⟩ j
  have hterm : ∀ a : Fin 4, |iteratedFDeriv ℝ 2
      (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) (s - (z (φ i)).time, 0)
      ![(0, EuclideanSpace.basisFun (Fin 4) ℝ a), (0, EuclideanSpace.basisFun (Fin 4) ℝ a)]| ≤
        ε / 8 := by
    intro a
    have hrw : iteratedFDeriv ℝ 2
        (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) (s - (z (φ i)).time, 0)
        ![(0, EuclideanSpace.basisFun (Fin 4) ℝ a), (0, EuclideanSpace.basisFun (Fin 4) ℝ a)] =
        spatialHessian (forwardChartCoord B y (fun i => (z i).time) p φ χ i j)
          (s - (z (φ i)).time, 0)
          ![EuclideanSpace.basisFun (Fin 4) ℝ a, EuclideanSpace.basisFun (Fin 4) ℝ a] := by
      simp only [spatialHessian, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hrw, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hn, mul_one]
    exact hUi _ hσK
  have hsum : |∑ a, iteratedFDeriv ℝ 2
      (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) (s - (z (φ i)).time, 0)
      ![(0, EuclideanSpace.basisFun (Fin 4) ℝ a), (0, EuclideanSpace.basisFun (Fin 4) ℝ a)]| ≤
        4 * (ε / 8) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hterm a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  obtain ⟨hH1a, hH1b⟩ := abs_le.1 hH1
  obtain ⟨hsa, hsb⟩ := abs_le.1 hsum
  rw [abs_le]
  constructor <;> linarith

/-- **`CentredPolePastLaplacianDecayStatement` over the one child.** If the decay failed,
a subsequence `ψ` would violate it at every index; A1 gives centred past flat charts along a
further subsequence `φ` of `ψ`, and `centredPoleLaplacian_eventually_of_charts` gives the decay
along `ψ ∘ φ`, a contradiction. -/
theorem centredPolePastLaplacianDecay_of_splittingL2
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E) (hFF : ForwardFlatChartsStatement.{u} E)
    (hJ : CentredForwardJointJetBoundsStatement.{u} E)
    (hHD : CentredForwardHeatDefectStatement.{u} E)
    (hC : CentredSplittingChartL2DecayStatement.{u} E) :
    CentredPolePastLaplacianDecayStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    j η ε hη hε
  by_contra hne
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  have hψt := hψ.tendsto_atTop
  obtain ⟨φ, hφ, U, χ, hreg, hflat⟩ := hA1 hdim hWA A (fun n => X (ψ n)) (fun n => e (ψ n))
    (fun n => y (ψ n)) (fun n => w (ψ n)) (fun n => T₀ (ψ n)) (fun n => L (ψ n))
    (fun n => z (ψ n)) (fun n => p (ψ n)) (fun n => B (ψ n)) (fun n => δ (ψ n))
    (fun n => D (ψ n)) (fun n => h1 (ψ n)) (h2.comp hψt) (fun n => h3 (ψ n)) (h4.comp hψt)
    (fun n => h5 (ψ n)) (fun n => h6 (ψ n)) (fun n => h7 (ψ n)) (fun n => h8 (ψ n))
    (fun n => h9 (ψ n)) (fun n => h10 (ψ n)) (fun n => h11 (ψ n)) (fun n => h12 (ψ n))
    (fun n => h13 (ψ n)) (fun n => h14 (ψ n)) (fun n => h15 (ψ n))
  obtain ⟨i, hi⟩ := (centredPoleLaplacian_eventually_of_charts hFF hJ hHD hC hdim hWA A
    (fun n => X (ψ n)) (fun n => e (ψ n))
    (fun n => y (ψ n)) (fun n => w (ψ n)) (fun n => T₀ (ψ n)) (fun n => L (ψ n))
    (fun n => z (ψ n)) (fun n => p (ψ n)) (fun n => B (ψ n)) (fun n => δ (ψ n))
    (fun n => D (ψ n)) (fun n => h1 (ψ n)) (h2.comp hψt) (fun n => h3 (ψ n)) (h4.comp hψt)
    (fun n => h5 (ψ n)) (fun n => h6 (ψ n)) (fun n => h7 (ψ n)) (fun n => h8 (ψ n))
    (fun n => h9 (ψ n)) (fun n => h10 (ψ n)) (fun n => h11 (ψ n)) (fun n => h12 (ψ n))
    (fun n => h13 (ψ n)) (fun n => h14 (ψ n)) (fun n => h15 (ψ n)) φ hφ U χ hreg hflat j hη
    hε).exists
  exact hbad (φ i) hi

end RicciFlow.Bamler.Structure
