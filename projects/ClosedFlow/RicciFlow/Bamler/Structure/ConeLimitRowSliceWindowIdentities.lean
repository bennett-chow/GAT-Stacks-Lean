/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSliceLimitIdentities
import RicciFlow.Bamler.Structure.ConeLimitRadialChartConvergence

/-! # The two row-slice window identities, over one limit-passage child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (line 5742), first paragraph. This file treats the two window
children `RowSliceWindowHessianStatement` and `RowSliceWindowGramStatement` of
`ConeLimitRowSliceLimitIdentities.lean`.

Both are closed (`rowSliceWindowHessian_of_children`, `rowSliceWindowGram_of_children`)
over one named child, `RowSliceWindowDefectLimitStatement` (limit passage): on every window
`R`, for every compact time interval `[σ₀, σ₁] ⊆ (-η, η)` and compact chart set `K' ⊆ U`,
the kernel floor `c₀` times the limit space-time defect integral over `[σ₀, σ₁] × c⁻¹(K')`
against the limit volume is at most the `liminf` of the row defect integrals over
`[t i + σ₀, t i + σ₁]`.

Proved here:

* the row steps: the row coordinate Hessian energy over the window is at most
  `6 δ_i`, from `IsStrongSplittingMap.hessian_energy_le_on_epsilon_band` at `ε = 1/3`
  (whose band `[T - 3, T - 1/3]` contains the window), and the row Gram defect is at most
  `ε` at every window time once `δ_i ≤ min (ε/4) (ε²/9)`, by
  `IsStrongSplittingMap.gram_l1_small` (whose band contains the window for `ε < 2/5`);
* the joint continuity of the two limit defects on the window, from the joint smoothness
  of the limit coordinates (cutoffs as in `ConeLimitRadialDefects.lean`);
* the shared lemma `eq_zero_of_chartBoxIntegrals`: a nonnegative defect, jointly continuous
  on `(-η, η) × U` in a chart, whose space-time volume integrals over every compact box
  vanish, vanishes there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Row defects -/

namespace ClosedUnitRicciSource
variable (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (w : Fin k → ℝ → X.data.M → ℝ)

/-- The row coordinate Hessian integrand `|∇²wₐ|²` at time `s`. -/
def coordinateHessianIntegrand (a : Fin k) (s : ℝ) (x : X.data.M) : ℝ :=
  normSq0S (X.data.S.base.metric s) x 2 (hessTensorAt (X.data.S.base.metric s) (w a s) x)

/-- The row Gram integrand `|⟨∇wₐ, ∇w_b⟩ - δ_ab|` at time `s`. -/
def coordinateGramIntegrand (a b : Fin k) (s : ℝ) (x : X.data.M) : ℝ :=
  |(X.data.S.base.metric s).inner x (gradientFun (X.data.S.base.metric s) (w a s) x)
      (gradientFun (X.data.S.base.metric s) (w b s) x) - (if a = b then 1 else 0)|

/-- The row coordinate Hessian energy `∫ |∇²wₐ|² dν_s`. -/
def coordinateHessianDefect (a : Fin k) (s : ℝ) : ℝ :=
  ∫ x, X.coordinateHessianIntegrand w a s x ∂X.rowMeasure s

/-- The row Gram defect `∫ |⟨∇wₐ, ∇w_b⟩ - δ_ab| dν_s`. -/
def coordinateGramDefect (a b : Fin k) (s : ℝ) : ℝ :=
  ∫ x, X.coordinateGramIntegrand w a b s x ∂X.rowMeasure s

end ClosedUnitRicciSource

/-! ## Limit defects -/

namespace RowSliceWindow
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {P : RowSlicePresentation X t}
  {c : OpenPartialHomeomorph P.Limit E4} {K : Set E4}

/-- The limit Hessian defect `|∇²Yₐ(σ)|²`. -/
def hessianDefect (R : RowSliceWindow y P c K) (a : Fin k) (σ : ℝ) (x : P.Limit) : ℝ :=
  normSq0S P.metric x 2 (hessTensorAt P.metric (R.coordinate a σ) x)

/-- The limit Gram defect `|⟨∇Yₐ(σ), ∇Y_b(σ)⟩ - δ_ab|`. -/
def gramDefect (R : RowSliceWindow y P c K) (a b : Fin k) (σ : ℝ) (x : P.Limit) : ℝ :=
  |P.metric.inner x (gradientFun P.metric (R.coordinate a σ) x)
      (gradientFun P.metric (R.coordinate b σ) x) - (if a = b then 1 else 0)|

/-- The limit space-time volume integral of a defect over `[σ₀, σ₁] × c⁻¹(K')`. -/
def windowIntegral (_R : RowSliceWindow y P c K) (D : ℝ → P.Limit → ℝ) (σ₀ σ₁ : ℝ)
    (K' : Set E4) : ℝ≥0∞ :=
  letI : MeasurableSpace P.Limit := borel P.Limit
  ∫⁻ σ in Icc σ₀ σ₁, ∫⁻ x in c.symm '' K', ENNReal.ofReal (D σ x)
    ∂riemannianVolumeMeasure (𝓡 4) P.Limit P.metric

end RowSliceWindow

/-! ## The child -/

/-- **Child (limit passage).** On every window of convergence, for every compact time
interval `[σ₀, σ₁] ⊆ (-η, η)` and compact chart set `K' ⊆ U`, the kernel floor times the
limit space-time integral of each defect over `[σ₀, σ₁] × c⁻¹(K')` against the limit
volume is at most the `liminf` of the row defect integrals over `[t i + σ₀, t i + σ₁]`.

Why true: at each window time the row conjugate measure is `K dvol_{g(t i + σ)}` with
`K ≥ c₀` on the chart image of `c⁻¹(K')` (`RowSliceWindow.floor_le`); on late rows the chart
is an injective immersion there (`RowSlicePresentation.eventually_chart_comp_symm`), so by
the area formula the pulled back row volume is the limit volume with a Jacobian density
converging uniformly to one (`metric_converges` at order zero). The pulled back row
integrands are continuous functions of the chart `2`-jets of the coordinates and the chart
`1`-jets of the metric coefficients, which converge uniformly on `[σ₀, σ₁] × K'`
(`coordinate_converges`, `metric_converges` at order one), so they converge uniformly to
the limit defects. The row integrands are nonnegative, so the row integral dominates its
chart part; Fatou in time gives the `liminf`. -/
def RowSliceWindowDefectLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4),
    c ∈ atlas E4 P.Limit →
  ∀ (K : Set E4) (R : RowSliceWindow y P c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' →
    (∀ a : Fin k, ENNReal.ofReal R.floor * R.windowIntegral (R.hessianDefect a) σ₀ σ₁ K' ≤
      liminf (fun i => rowWindowIntegral
        ((X (P.subsequence (R.subsequence i))).coordinateHessianDefect
          (y (P.subsequence (R.subsequence i))) a)
        (t (P.subsequence (R.subsequence i))) σ₀ σ₁) atTop) ∧
    ∀ a b : Fin k, ENNReal.ofReal R.floor * R.windowIntegral (R.gramDefect a b) σ₀ σ₁ K' ≤
      liminf (fun i => rowWindowIntegral
        ((X (P.subsequence (R.subsequence i))).coordinateGramDefect
          (y (P.subsequence (R.subsequence i))) a b)
        (t (P.subsequence (R.subsequence i))) σ₀ σ₁) atTop

/-! ## Row steps -/

section RowSteps
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **Row step, Hessian.** The row coordinate Hessian energies over the window are
eventually small. -/
theorem SplitStaticRows.window_coordinateHessian_small (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {σ₀ σ₁ : ℝ} (h0 : -1 / 2 < σ₀)
    (h1 : σ₁ < 1 / 2) (a : Fin k) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (2 / 5)) :
    ∀ᶠ n in atTop, rowWindowIntegral ((X n).coordinateHessianDefect (y n) a) (t n) σ₀ σ₁ ≤
      ENNReal.ofReal ε := by
  have hm0 : (0 : ℝ) < min (1 / 6) (ε / 6) := lt_min (by norm_num) (by linarith [hε.1])
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hm0)] with n hn
  have hδ := hrows.tolerance_pos n
  have hδ6 : δ n ≤ 1 / 6 := hn.le.trans (min_le_left _ _)
  have hδε : δ n ≤ ε / 6 := hn.le.trans (min_le_right _ _)
  have hinv : (6 : ℝ) ≤ (δ n)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  obtain ⟨hks, -, -, -, -⟩ := hrows.time_bounds hage n
  have hgl := (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular n)
  have hendδ : splittingEnd (X n).time (δ n) 1 ≤ (X n).time := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hbandδ : Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      Icc (X n).kernelStart (X n).time := Icc_subset_Icc (hrows.kernel_start n) hendδ
  have hflowδ : Ioo (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      (X n).domain.regular := Ioo_subset_Icc_self.trans (hbandδ.trans (hrows.regular n))
  have hcarrierδ : Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      (X n).domain.carrier :=
    (hbandδ.trans (hrows.regular n)).trans (X n).domain.regular_subset
  have hsub : Icc (splittingStart (X n).time (1 / 3) 1) (splittingEnd (X n).time (1 / 3) 1) ⊆
      Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) := by
    apply Icc_subset_Icc <;> simp only [splittingStart, splittingEnd, one_pow, mul_one] <;>
      norm_num <;> linarith
  have hlt : splittingStart (X n).time (1 / 3) 1 < splittingEnd (X n).time (1 / 3) 1 := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    norm_num
  have hband : Icc (splittingStart (X n).time (1 / 3) 1) (splittingEnd (X n).time (1 / 3) 1) ⊆
      Icc (X n).kernelStart (X n).time := hsub.trans hbandδ
  have hb := (hrows.split n).hessian_energy_le_on_epsilon_band (X n).data.isSolution
    (X n).isKernel hgl (hrows.kernel_start n) le_rfl hflowδ hcarrierδ hδ (ε := 1 / 3)
    ⟨by norm_num, by norm_num⟩ (by linarith) one_pos a
  have hu := ((hrows.split n).smooth a).mono (prod_mono hsub Subset.rfl)
  have hm := hgl.contMDiffOn.mono (prod_mono hband Subset.rfl)
  have hmetric := (X n).data.isSolution.smoothMetric.metricTensor_cont.mono
    (hsub.trans hcarrierδ)
  have hf := hessTensorAt_normSq_family_continuousOn (X n).data.S.base.metric
    (uniqueDiffOn_Icc hlt) hm hmetric (y n a) hu
  have hat : (X n).kernelStart < (X n).time := by linarith
  have hcont := (X n).isKernel.continuousOn_conjugate_moving_integral hgl hat le_rfl
    (X n).data.basepoint hband (fun s x => normSq0S ((X n).data.S.base.metric s) x 2
      (hessTensorAt ((X n).data.S.base.metric s) (y n a s) x)) hf
  have hF (s : ℝ) : 0 ≤ (X n).coordinateHessianDefect (y n) a s :=
    integral_nonneg fun _ => normSq0S_nonneg _ _ _ _
  have h := rowWindowIntegral_le_of_band hF (by norm_num : (1 / 3 : ℝ) ∈ Ioo 0 (2 / 5))
    (hage n) h0 h1 hcont.integrableOn_Icc hb
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- **Row step, Gram.** The row Gram defects over the window are eventually small. -/
theorem SplitStaticRows.window_coordinateGram_small (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {σ₀ σ₁ : ℝ} (h0 : -1 / 2 < σ₀)
    (h1 : σ₁ < 1 / 2) (a b : Fin k) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) (2 / 5)) :
    ∀ᶠ n in atTop, rowWindowIntegral ((X n).coordinateGramDefect (y n) a b) (t n) σ₀ σ₁ ≤
      ENNReal.ofReal ε := by
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hinvε : 5 / 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε.1]
    linarith [hε.2]
  have hm0 : (0 : ℝ) < min (ε / 4) (ε ^ 2 / 9) :=
    lt_min (by linarith [hε.1]) (by have := hε.1; positivity)
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hm0)] with n hn
  have hδ := hrows.tolerance_pos n
  obtain ⟨hks, -, -, hT1, hT2⟩ := hrows.time_bounds hage n
  have hgl := (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular n)
  have hendδ : splittingEnd (X n).time (δ n) 1 ≤ (X n).time := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hbandδ : Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      Icc (X n).kernelStart (X n).time := Icc_subset_Icc (hrows.kernel_start n) hendδ
  have hflowδ : Ioo (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      (X n).domain.regular := Ioo_subset_Icc_self.trans (hbandδ.trans (hrows.regular n))
  have hcarrierδ : Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      (X n).domain.carrier :=
    (hbandδ.trans (hrows.regular n)).trans (X n).domain.regular_subset
  have hpt (s : ℝ) (hs : s ∈ Icc (t n + σ₀) (t n + σ₁)) :
      ENNReal.ofReal ((X n).coordinateGramDefect (y n) a b s) ≤ ENNReal.ofReal ε := by
    refine ENNReal.ofReal_le_ofReal ?_
    refine (hrows.split n).gram_l1_small (X n).data.isSolution (X n).isKernel hgl
      (hrows.kernel_start n) le_rfl hflowδ hcarrierδ hδ hε1 hn.le one_pos ?_ a b
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith [hs.1, hs.2, hε.2]
  unfold rowWindowIntegral
  calc ∫⁻ s in Icc (t n + σ₀) (t n + σ₁),
        ENNReal.ofReal ((X n).coordinateGramDefect (y n) a b s)
      ≤ ∫⁻ _ in Icc (t n + σ₀) (t n + σ₁), ENNReal.ofReal ε :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal ε * volume (Icc (t n + σ₀) (t n + σ₁)) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ε * 1 := by
        gcongr
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_one.mpr (by linarith)
    _ = ENNReal.ofReal ε := mul_one _

end RowSteps

/-! ## Vanishing on the window -/

/-- **Zero box integrals detect zeros.** A nonnegative defect, jointly continuous on
`(-η, η) × U` in a chart, whose space-time volume integrals over every compact box of the
window vanish, vanishes on the window. -/
theorem eq_zero_of_chartBoxIntegrals {N : Type*} [TopologicalSpace N] [ChartedSpace E4 N]
    [IsManifold (𝓡 4) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 4) N) (c : OpenPartialHomeomorph N E4)
    {η : ℝ} {U : Set E4} (hU : IsOpen U) (hUt : U ⊆ c.target) {D : ℝ → N → ℝ}
    (hD0 : ∀ σ x, 0 ≤ D σ x)
    (hDc : ContinuousOn (fun p : ℝ × E4 => D p.1 (c.symm p.2)) (Ioo (-η) η ×ˢ U))
    (hint : ∀ σ₀ σ₁ : ℝ, -η < σ₀ → σ₁ < η → ∀ K' ⊆ U, IsCompact K' →
      letI : MeasurableSpace N := borel N
      ∫⁻ σ in Icc σ₀ σ₁, ∫⁻ x in c.symm '' K', ENNReal.ofReal (D σ x)
        ∂riemannianVolumeMeasure (𝓡 4) N g = 0)
    {σ : ℝ} (hσ : σ ∈ Ioo (-η) η) {z : E4} (hz : z ∈ U) : D σ (c.symm z) = 0 := by
  let _ : MeasurableSpace N := borel N
  have _ : BorelSpace N := ⟨rfl⟩
  have _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 4) g
  let O := Ioo (-η) η ×ˢ U
  have hO : IsOpen O := isOpen_Ioo.prod hU
  have hp0 : (σ, z) ∈ O := ⟨hσ, hz⟩
  by_contra hne
  have hDpos : 0 < D σ (c.symm z) := lt_of_le_of_ne (hD0 _ _) (Ne.symm hne)
  have hev := ((hDc.continuousAt (hO.mem_nhds hp0)).eventually
    (lt_mem_nhds (half_lt_self hDpos))).and (hO.mem_nhds hp0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr
  have hbox (s : ℝ) (hs : s ∈ Icc (σ - ρ) (σ + ρ)) (w : E4) (hw' : w ∈ closedBall z ρ) :
      D σ (c.symm z) / 2 < D s (c.symm w) ∧ (s, w) ∈ O := by
    have hs' : dist s σ ≤ ρ := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hs.1, hs.2]
    have hd : dist (s, w) (σ, z) < r := by
      rw [Prod.dist_eq]
      exact max_lt (hs'.trans_lt (half_lt_self hr))
        ((mem_closedBall.mp hw').trans_lt (half_lt_self hr))
    exact hball hd
  have hzc : z ∈ closedBall z ρ := mem_closedBall_self hρ0.le
  have hσ0 : -η < σ - ρ := (hbox (σ - ρ) ⟨le_rfl, by linarith⟩ z hzc).2.1.1
  have hσ1 : σ + ρ < η := (hbox (σ + ρ) ⟨by linarith, le_rfl⟩ z hzc).2.1.2
  have hKsub : closedBall z ρ ⊆ U := fun w hw' =>
    (hbox σ ⟨by linarith, by linarith⟩ w hw').2.2
  have hKc : IsCompact (closedBall z ρ) := isCompact_closedBall z ρ
  have hzero := hint (σ - ρ) (σ + ρ) hσ0 hσ1 _ hKsub hKc
  let S := c.symm '' closedBall z ρ
  have hS : MeasurableSet S :=
    (hKc.image_of_continuousOn (c.continuousOn_symm.mono
      (hKsub.trans hUt))).isClosed.measurableSet
  have hSpos : 0 < riemannianVolumeMeasure (𝓡 4) N g S := by
    have hsub : ball z ρ ⊆ c.symm.source := by
      rw [c.symm_source]
      exact ball_subset_closedBall.trans (hKsub.trans hUt)
    have hopen := c.symm.isOpen_image_of_subset_source isOpen_ball hsub
    have hpos := hopen.measure_pos (riemannianVolumeMeasure (𝓡 4) N g)
      ⟨c.symm z, z, mem_ball_self hρ0, rfl⟩
    exact hpos.trans_le (measure_mono (image_mono ball_subset_closedBall))
  let C : ℝ≥0∞ := ENNReal.ofReal (D σ (c.symm z) / 2)
  have hinner (s : ℝ) (hs : s ∈ Icc (σ - ρ) (σ + ρ)) :
      C * riemannianVolumeMeasure (𝓡 4) N g S ≤
        ∫⁻ x in S, ENNReal.ofReal (D s x) ∂riemannianVolumeMeasure (𝓡 4) N g := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_iff' hS).mpr (Eventually.of_forall ?_))
    rintro x ⟨w, hw', rfl⟩
    exact ENNReal.ofReal_le_ofReal (hbox s hs w hw').1.le
  have hlow : C * riemannianVolumeMeasure (𝓡 4) N g S * volume (Icc (σ - ρ) (σ + ρ)) ≤
      ∫⁻ s in Icc (σ - ρ) (σ + ρ), ∫⁻ x in S, ENNReal.ofReal (D s x)
        ∂riemannianVolumeMeasure (𝓡 4) N g := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall hinner))
  rw [hzero] at hlow
  have hCpos : 0 < C := ENNReal.ofReal_pos.mpr (half_pos hDpos)
  have hIpos : 0 < volume (Icc (σ - ρ) (σ + ρ)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hprod : 0 < C * riemannianVolumeMeasure (𝓡 4) N g S * volume (Icc (σ - ρ) (σ + ρ)) :=
    ENNReal.mul_pos (ENNReal.mul_pos hCpos.ne' hSpos.ne').ne' hIpos.ne'
  exact absurd hlow (not_le.mpr hprod)

/-! ## Joint continuity of the limit defects -/

section LocalDefects
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N]
  [T2Space N]

/-- The Hessian energy of a static metric of a family smooth on an open space-time set
`J × O` is jointly continuous there. -/
theorem hessian_normSq_continuousOn_of_local (g : SmoothRiemannianMetric (𝓡 4) N)
    {J : Set ℝ} {O : Set N} (hJ : IsOpen J) (hO : IsOpen O) {u : ℝ → N → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × N => normSq0S g p.2 2 (hessTensorAt g (u p.1) p.2))
      (J ×ˢ O) := by
  intro p hp
  obtain ⟨s, d, f', y', hsd, hnhds, hf', -, hev⟩ :=
    exists_local_model (k := 1) hJ hO hu (y := fun _ => u) (fun _ => hu) hp
  have hN : Icc s d ×ˢ (univ : Set N) ∈ 𝓝 p := prod_mem_nhds hnhds univ_mem
  have hc := hessTensorAt_normSq_family_continuousOn (fun _ => g) (uniqueDiffOn_Icc hsd)
    (contMDiffOn_const_metric_family g _) (metricTensor_const_family_cont g hsd.le) f' hf'
  refine ((hc.continuousAt hN).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [hev] with q hq
  exact congrArg (normSq0S g q.2 2) (hessTensorAt_congr_of_eventuallyEq g hq.1)

/-- The Gram defect of a static metric of two families smooth on an open space-time set
`J × O` is jointly continuous there. -/
theorem gram_continuousOn_of_local (g : SmoothRiemannianMetric (𝓡 4) N)
    {J : Set ℝ} {O : Set N} (hJ : IsOpen J) (hO : IsOpen O) {u v : ℝ → N → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ O))
    (hv : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (Function.uncurry v) (J ×ˢ O)) (e : ℝ) :
    ContinuousOn (fun p : ℝ × N => |g.inner p.2 (gradientFun g (u p.1) p.2)
      (gradientFun g (v p.1) p.2) - e|) (J ×ˢ O) := by
  intro p hp
  obtain ⟨s, d, f', y', -, hnhds, hf', hy', hev⟩ :=
    exists_local_model (k := 1) hJ hO hu (y := fun _ => v) (fun _ => hv) hp
  have hN : Icc s d ×ˢ (univ : Set N) ∈ 𝓝 p := prod_mem_nhds hnhds univ_mem
  have hc := ((gradient_inner_continuousOn_family (fun _ => g)
    (contMDiffOn_const_metric_family g (Icc s d ×ˢ univ)) f' (y' 0) hf' (hy' 0)).sub
      (continuousOn_const (c := e))).abs
  refine ((hc.continuousAt hN).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [hev] with q hq
  have e1 : gradientFun g (u q.1) q.2 = gradientFun g (f' q.1) q.2 :=
    gradFun_congr_of_eventuallyEq g hq.1
  have e2 : gradientFun g (v q.1) q.2 = gradientFun g (y' 0 q.1) q.2 :=
    gradFun_congr_of_eventuallyEq g (hq.2 0)
  simp only [e1, e2, Pi.sub_apply]

end LocalDefects

/-- **Joint continuity of the limit defects** on the window. -/
theorem RowSliceWindow.defects_continuousOn {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {t : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {P : RowSlicePresentation X t}
    {c : OpenPartialHomeomorph P.Limit E4} (hc : c ∈ atlas E4 P.Limit) {K : Set E4}
    (R : RowSliceWindow y P c K) :
    (∀ a : Fin k, ContinuousOn (fun p : ℝ × E4 => R.hessianDefect a p.1 (c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd)) ∧
    ∀ a b : Fin k, ContinuousOn (fun p : ℝ × E4 => R.gramDefect a b p.1 (c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) := by
  have hsub : R.nbhd ⊆ c.symm.source := by
    rw [c.symm_source]
    exact R.nbhd_subset
  have hO : IsOpen (c.symm '' R.nbhd) := c.symm.isOpen_image_of_subset_source R.nbhd_open hsub
  have hy (a : Fin k) := contMDiffOn_uncurry_of_chart hc R.nbhd_subset (R.coordinate_smooth a)
  have hφ : ContinuousOn (fun p : ℝ × E4 => (p.1, c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) :=
    continuous_fst.continuousOn.prodMk
      (c.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => R.nbhd_subset hp.2)
  have hmaps : MapsTo (fun p : ℝ × E4 => (p.1, c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) (Ioo (-R.width) R.width ×ˢ (c.symm '' R.nbhd)) :=
    fun p hp => ⟨hp.1, p.2, hp.2, rfl⟩
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · exact ((hessian_normSq_continuousOn_of_local P.metric isOpen_Ioo hO (hy a)).comp hφ
      hmaps).congr fun p _ => rfl
  · exact ((gram_continuousOn_of_local P.metric isOpen_Ioo hO (hy a) (hy b)
      (if a = b then 1 else 0)).comp hφ hmaps).congr fun p _ => rfl

/-! ## The limit passage, over two children -/

/-- The row conjugate measure at time `s` pulled back to the limit through the `i`-th chart
of a row-slice presentation. -/
def RowSlicePresentation.pullbackMeasure {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}
    (P : RowSlicePresentation X t) (i : ℕ) (s : ℝ) : @Measure P.Limit (borel P.Limit) :=
  letI : MeasurableSpace P.Limit := borel P.Limit
  Measure.map Subtype.val (((X (P.subsequence i)).rowMeasure s).comap
    ((P.domain i).domRestrict (P.chart i)))

/-- **Child (measure in the chart).** On the compact chart set `c⁻¹(K')`, for every `η > 0`,
the pulled back row conjugate measures at the window times `t i + σ`, `σ ∈ [σ₀, σ₁]`, are
eventually at least `c₀ - η` times the limit volume.

Why true: the row conjugate measure is `K dvol_{g(t i + σ)}` (`t i + σ < T`), and `K ≥ c₀`
at the chart images of points of `U` (`RowSliceWindow.floor_le`). On late rows the chart is
an injective immersion near `c⁻¹(K')` (`RowSlicePresentation.eventually_chart_comp_symm`), so
by the area formula (`ParamDensityTransfer`) the pulled back row volume on `c⁻¹(K')` is the
limit volume times `√det(Φ^* g(t i + σ)) / √det(g∞)` in the chart, which converges to one
uniformly on `[σ₀, σ₁] × K'` by `metric_converges` at order zero (as in
`pullbackMeasure_restrict_eq` and `chartDensity_uconv` of `ConeLimitRadialChartDensity.lean`
for a static split limit). -/
def RowSliceChartMeasureStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4),
    c ∈ atlas E4 P.Limit →
  ∀ (K : Set E4) (R : RowSliceWindow y P c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' → ∀ η : ℝ, 0 < η →
  letI : MeasurableSpace P.Limit := borel P.Limit
  ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁,
    ENNReal.ofReal (R.floor - η) •
        (riemannianVolumeMeasure (𝓡 4) P.Limit P.metric).restrict (c.symm '' K') ≤
      (P.pullbackMeasure (R.subsequence i)
        (t (P.subsequence (R.subsequence i)) + σ)).restrict (c.symm '' K')

/-- **Child (integrands in the chart).** The row Hessian and Gram integrands at the window
times `t i + σ`, read through the charts, converge to the limit defects uniformly on
`[σ₀, σ₁] × c⁻¹(K')`.

Why true: on late rows `Φ = chart ∘ c.symm` is a local diffeomorphism near `K'`
(`RowSlicePresentation.eventually_chart_comp_symm`; both sides have dimension four), so the
row integrands at `Φ z` are the chart expressions of `|∇²u|²` and `|⟨∇u, ∇v⟩ - δ|` for the
pulled back metric coefficients `G_i(σ, z)` (`rowMetricCoord`) and the pulled back coordinates
`u_i(σ, z) = y_i(t i + σ, Φ z)`. These are continuous functions of the `2`-jets of `u_i` and
the `1`-jets and inverse of `G_i`. On the compact box `[σ₀, σ₁] × K' ⊆ (-η, η) × U` the
`u_i` converge in `C²` to `Yₐ(σ) ∘ c.symm` (`coordinate_converges`), and the `G_i` converge
in `C¹` to the positive definite static limit coefficients (`metric_converges`), so the
integrands converge uniformly. -/
def RowSliceChartIntegrandStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (P : RowSlicePresentation X t) (c : OpenPartialHomeomorph P.Limit E4),
    c ∈ atlas E4 P.Limit →
  ∀ (K : Set E4) (R : RowSliceWindow y P c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' → ∀ η : ℝ, 0 < η →
  ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K',
    (∀ a : Fin k, |(X (P.subsequence (R.subsequence i))).coordinateHessianIntegrand
        (y (P.subsequence (R.subsequence i))) a (t (P.subsequence (R.subsequence i)) + σ)
        (P.chart (R.subsequence i) x) - R.hessianDefect a σ x| ≤ η) ∧
    ∀ a b : Fin k, |(X (P.subsequence (R.subsequence i))).coordinateGramIntegrand
        (y (P.subsequence (R.subsequence i))) a b (t (P.subsequence (R.subsequence i)) + σ)
        (P.chart (R.subsequence i) x) - R.gramDefect a b σ x| ≤ η

/-- **The slice comparison.** If `ν ≥ (c₀ - η) μ` on `S` and `F ≥ D - η` there, with
`0 ≤ D ≤ B`, then `c₀ ∫_S D dμ ≤ ∫_S F dν + μ(S) η (B + c₀)`. -/
theorem floor_mul_setLIntegral_le {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    {S : Set α} (hS : MeasurableSet S) {D F : α → ℝ} {c₀ B η : ℝ} (hη : 0 ≤ η)
    (hηc : η ≤ c₀) (hD : ∀ x ∈ S, 0 ≤ D x ∧ D x ≤ B) (hF : ∀ x ∈ S, D x - η ≤ F x)
    (hν : ENNReal.ofReal (c₀ - η) • μ.restrict S ≤ ν.restrict S) :
    ENNReal.ofReal c₀ * ∫⁻ x in S, ENNReal.ofReal (D x) ∂μ ≤
      ∫⁻ x in S, ENNReal.ofReal (F x) ∂ν + μ S * ENNReal.ofReal (η * (B + c₀)) := by
  have hc0 : 0 ≤ c₀ - η := sub_nonneg.mpr hηc
  calc ENNReal.ofReal c₀ * ∫⁻ x in S, ENNReal.ofReal (D x) ∂μ
      = ∫⁻ x in S, ENNReal.ofReal (c₀ * D x) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hS fun x _ => ?_
        rw [ENNReal.ofReal_mul (hη.trans hηc)]
    _ ≤ ∫⁻ x in S, (ENNReal.ofReal (c₀ - η) * ENNReal.ofReal (F x) +
          ENNReal.ofReal (η * (B + c₀))) ∂μ := by
        refine setLIntegral_mono' hS fun x hx => ?_
        obtain ⟨h0, h1⟩ := hD x hx
        have hF' := mul_le_mul_of_nonneg_left (hF x hx) hc0
        have hηD := mul_le_mul_of_nonneg_left h1 hη
        rw [← ENNReal.ofReal_mul hc0]
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        nlinarith
    _ = ENNReal.ofReal (c₀ - η) * ∫⁻ x in S, ENNReal.ofReal (F x) ∂μ +
          μ S * ENNReal.ofReal (η * (B + c₀)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const, mul_comm (ENNReal.ofReal (η * (B + c₀)))]
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (F x) ∂ν + μ S * ENNReal.ofReal (η * (B + c₀)) := by
        gcongr
        rw [← smul_eq_mul, ← lintegral_smul_measure]
        exact lintegral_mono' hν le_rfl

section RowRegularity
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **Row regularity.** At every time of the window `(t - 1/2, t + 1/2)` the row Hessian and
Gram integrands are integrable against the row conjugate measure. -/
theorem SplitStaticRows.coordinateIntegrands_integrable (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ) {σ : ℝ}
    (hσ : σ ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    (∀ a : Fin k, Integrable ((X n).coordinateHessianIntegrand (y n) a (t n + σ))
      ((X n).rowMeasure (t n + σ))) ∧
    ∀ a b : Fin k, Integrable ((X n).coordinateGramIntegrand (y n) a b (t n + σ))
      ((X n).rowMeasure (t n + σ)) := by
  have hδ := hrows.tolerance_pos n
  have hδ1 : δ n < 1 := (hrows.tolerance_le n).trans_lt (by norm_num)
  obtain ⟨hks, hss, hse, hT1, hT2⟩ := hrows.time_bounds hage n
  have hgl := (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular n)
  have hendδ : splittingEnd (X n).time (δ n) 1 ≤ (X n).time := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hbandδ : Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      Icc (X n).kernelStart (X n).time := Icc_subset_Icc (hrows.kernel_start n) hendδ
  have hcarrierδ : Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) ⊆
      (X n).domain.carrier :=
    (hbandδ.trans (hrows.regular n)).trans (X n).domain.regular_subset
  have hlt := (splitting_time_order (T := (X n).time) hδ hδ1 one_pos).1
  have hs : t n + σ ∈ Icc (splittingStart (X n).time (δ n) 1)
      (splittingEnd (X n).time (δ n) 1) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hsk := hbandδ hs
  have _ := (X n).isKernel.isProbabilityMeasure_conjugate hsk.1 hsk.2 le_rfl
    (X n).data.basepoint
  have hm := hgl.contMDiffOn.mono (prod_mono hbandδ Subset.rfl)
  have hmetric := (X n).data.isSolution.smoothMetric.metricTensor_cont.mono hcarrierδ
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have hc := hessTensorAt_normSq_family_continuousOn (X n).data.S.base.metric
      (uniqueDiffOn_Icc hlt) hm hmetric (y n a) ((hrows.split n).smooth a)
    exact (continuousOn_univ.mp (ContinuousOn.uncurry_left
      (f := (X n).coordinateHessianIntegrand (y n) a) _ hs hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have hc := ((gradient_inner_continuousOn_family (X n).data.S.base.metric hm (y n a) (y n b)
      ((hrows.split n).smooth a) ((hrows.split n).smooth b)).sub
        (continuousOn_const (c := if a = b then (1 : ℝ) else 0))).abs
    exact (continuousOn_univ.mp (ContinuousOn.uncurry_left
      (f := (X n).coordinateGramIntegrand (y n) a b) _ hs hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end RowRegularity

/-- **Limit passage**, closed over the measure and integrand children. -/
theorem rowSliceWindowDefectLimit_of_children {k : ℕ}
    (hmeas : RowSliceChartMeasureStatement.{u} E k)
    (hintg : RowSliceChartIntegrandStatement.{u} E k) :
    RowSliceWindowDefectLimitStatement.{u} E k := by
  intro hdim A X δ y hrows htime t hage P c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  let _ : MeasurableSpace P.Limit := borel P.Limit
  have _ : BorelSpace P.Limit := ⟨rfl⟩
  have _ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 4) P.Limit P.metric) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have hw := R.width_le
  have hKt : K' ⊆ c.target := hK'.trans R.nbhd_subset
  have hScpt : IsCompact (c.symm '' K') :=
    hK'c.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hSm : MeasurableSet (c.symm '' K') := hScpt.isClosed.measurableSet
  have hV : riemannianVolumeMeasure (𝓡 4) P.Limit P.metric (c.symm '' K') ≠ ⊤ :=
    hScpt.measure_lt_top.ne
  have hbox : IsCompact (Icc σ₀ σ₁ ×ˢ K') := isCompact_Icc.prod hK'c
  have hboxsub : Icc σ₀ σ₁ ×ˢ K' ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd :=
    prod_mono (Icc_subset_Ioo h0 h1) hK'
  have hbound (D : ℝ → P.Limit → ℝ)
      (hD : ContinuousOn (fun p : ℝ × E4 => D p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K', |D σ x| ≤ B := by
    obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn (hD.mono hboxsub)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    rintro σ hσ _ ⟨z, hz, rfl⟩
    have := hB (σ, z) ⟨hσ, hz⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hwin (σ : ℝ) (hσ : σ ∈ Icc σ₀ σ₁) : σ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨hcH, hcG⟩ := R.defects_continuousOn hc
  have hmeas' := hmeas hdim A X δ y hrows htime t hage P c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  have hintg' := hintg hdim A X δ y hrows htime t hage P c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  have key (D : ℝ → P.Limit → ℝ) (hD0 : ∀ σ x, 0 ≤ D σ x)
      (hDc : ContinuousOn (fun p : ℝ × E4 => D p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd))
      (F : ∀ i, ℝ → (X (P.subsequence (R.subsequence i))).data.M → ℝ)
      (hF0 : ∀ i s x, 0 ≤ F i s x)
      (hFi : ∀ i, ∀ σ ∈ Icc σ₀ σ₁, Integrable (F i (t (P.subsequence (R.subsequence i)) + σ))
        ((X (P.subsequence (R.subsequence i))).rowMeasure
          (t (P.subsequence (R.subsequence i)) + σ)))
      (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K',
        |F i (t (P.subsequence (R.subsequence i)) + σ) (P.chart (R.subsequence i) x) -
          D σ x| ≤ η) :
      ENNReal.ofReal R.floor * R.windowIntegral D σ₀ σ₁ K' ≤
        liminf (fun i => rowWindowIntegral (fun s => ∫ x, F i s x
          ∂(X (P.subsequence (R.subsequence i))).rowMeasure s)
          (t (P.subsequence (R.subsequence i))) σ₀ σ₁) atTop := by
    obtain ⟨B, hB0, hB⟩ := hbound D hDc
    unfold RowSliceWindow.windowIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_le_liminf_rowWindowIntegral fun ε hε => ?_
    obtain ⟨η₀, hη₀, hη₀ε⟩ := exists_pos_measure_mul_ofReal_le hV
      (B := B + R.floor) (by linarith [R.floor_pos]) hε
    let η := min η₀ R.floor
    have hη : 0 < η := lt_min hη₀ R.floor_pos
    filter_upwards [hmeas' η hη, hconv η hη] with i hmi hci σ hσ
    have hsl := floor_mul_setLIntegral_le (riemannianVolumeMeasure (𝓡 4) P.Limit P.metric)
      (P.pullbackMeasure (R.subsequence i) (t (P.subsequence (R.subsequence i)) + σ)) hSm
      (D := D σ) (F := fun x => F i (t (P.subsequence (R.subsequence i)) + σ)
        (P.chart (R.subsequence i) x)) (B := B) hη.le (min_le_right _ _)
      (fun x hx => ⟨hD0 σ x, (le_abs_self _).trans (hB σ hσ x hx)⟩)
      (fun x hx => by
        have := (abs_le.mp (hci σ hσ x hx)).1
        linarith) (hmi σ hσ)
    refine hsl.trans (add_le_add ?_ ?_)
    · exact lintegral_comap_domRestrict_le ((P.domain_open _).measurableSet)
        (P.chart_embedding (R.subsequence i)) _ (hF0 i _) (hFi i σ hσ) _
    · refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) hη₀ε
      have hηη : η ≤ η₀ := min_le_left _ _
      have hBf : 0 ≤ B + R.floor := by linarith [R.floor_pos]
      have h1 : η * (B + R.floor) ≤ η₀ * (B + R.floor) := mul_le_mul_of_nonneg_right hηη hBf
      have h2 : 0 ≤ η₀ * η₀ := mul_nonneg hη₀.le hη₀.le
      linarith
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · exact key (R.hessianDefect a) (fun _ _ => normSq0S_nonneg _ _ _ _) (hcH a)
      (fun i => (X (P.subsequence (R.subsequence i))).coordinateHessianIntegrand
        (y (P.subsequence (R.subsequence i))) a)
      (fun _ _ _ => normSq0S_nonneg _ _ _ _)
      (fun i σ hσ => (hrows.coordinateIntegrands_integrable hage _ (hwin σ hσ)).1 a)
      (fun η hη => (hintg' η hη).mono fun i hi σ hσ x hx => (hi σ hσ x hx).1 a)
  · exact key (R.gramDefect a b) (fun _ _ => abs_nonneg _) (hcG a b)
      (fun i => (X (P.subsequence (R.subsequence i))).coordinateGramIntegrand
        (y (P.subsequence (R.subsequence i))) a b)
      (fun _ _ _ => abs_nonneg _)
      (fun i σ hσ => (hrows.coordinateIntegrands_integrable hage _ (hwin σ hσ)).2 a b)
      (fun η hη => (hintg' η hη).mono fun i hi σ hσ x hx => (hi σ hσ x hx).2 a b)

/-! ## The closures -/

/-- On a window, the vanishing of every box integral of a defect, from the limit passage
and a row step. -/
theorem RowSliceWindow.windowIntegral_eq_zero {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {t : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {P : RowSlicePresentation X t}
    {c : OpenPartialHomeomorph P.Limit E4} {K : Set E4} (R : RowSliceWindow y P c K)
    {D : ℝ → P.Limit → ℝ} {σ₀ σ₁ : ℝ} {K' : Set E4} {u : ℕ → ℝ≥0∞}
    (hle : ENNReal.ofReal R.floor * R.windowIntegral D σ₀ σ₁ K' ≤
      liminf (fun i => u (P.subsequence (R.subsequence i))) atTop)
    (hu : ∀ ε ∈ Ioo (0 : ℝ) (2 / 5), ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal ε) :
    R.windowIntegral D σ₀ σ₁ K' = 0 := by
  have hj : Tendsto (fun i => P.subsequence (R.subsequence i)) atTop atTop :=
    P.strictMono.tendsto_atTop.comp R.strictMono.tendsto_atTop
  have h := eq_zero_of_le_liminf_rows hj hle hu
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' (ENNReal.ofReal_pos.mpr R.floor_pos).ne'
  · exact h'

/-- **`RowSliceWindowHessianStatement`**, closed over the limit-passage child. -/
theorem rowSliceWindowHessian_of_children {k : ℕ}
    (hlim : RowSliceWindowDefectLimitStatement.{u} E k) :
    RowSliceWindowHessianStatement.{u} E k := by
  intro hdim A X δ y hrows htime t hage P c hc K R a σ hσ z hz
  let _ : MeasurableSpace P.Limit := borel P.Limit
  have _ : BorelSpace P.Limit := ⟨rfl⟩
  have hw := R.width_le
  have hD := eq_zero_of_chartBoxIntegrals P.metric c R.nbhd_open R.nbhd_subset
    (D := R.hessianDefect a) (fun _ _ => normSq0S_nonneg _ _ _ _)
    ((R.defects_continuousOn hc).1 a) (fun σ₀ σ₁ h0 h1 K' hK' hK'c =>
      R.windowIntegral_eq_zero
        ((hlim hdim A X δ y hrows htime t hage P c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).1 a)
        (fun ε hε => hrows.window_coordinateHessian_small hage (by linarith)
          (by linarith) a ε hε)) hσ hz
  exact (normSq0S_eq_zero_iff _ _ _ _).mp hD

/-- **`RowSliceWindowGramStatement`**, closed over the limit-passage child. -/
theorem rowSliceWindowGram_of_children {k : ℕ}
    (hlim : RowSliceWindowDefectLimitStatement.{u} E k) :
    RowSliceWindowGramStatement.{u} E k := by
  intro hdim A X δ y hrows htime t hage P c hc K R a b σ hσ z hz
  let _ : MeasurableSpace P.Limit := borel P.Limit
  have _ : BorelSpace P.Limit := ⟨rfl⟩
  have hw := R.width_le
  have hD := eq_zero_of_chartBoxIntegrals P.metric c R.nbhd_open R.nbhd_subset
    (D := R.gramDefect a b) (fun _ _ => abs_nonneg _)
    ((R.defects_continuousOn hc).2 a b) (fun σ₀ σ₁ h0 h1 K' hK' hK'c =>
      R.windowIntegral_eq_zero
        ((hlim hdim A X δ y hrows htime t hage P c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c).2 a b)
        (fun ε hε => hrows.window_coordinateGram_small hage (by linarith)
          (by linarith) a b ε hε)) hσ hz
  exact sub_eq_zero.mp (abs_eq_zero.mp hD)

/-- **`RowSliceWindowHessianStatement`**, closed over the measure and integrand children. -/
theorem rowSliceWindowHessian_of_chartChildren {k : ℕ}
    (hmeas : RowSliceChartMeasureStatement.{u} E k)
    (hintg : RowSliceChartIntegrandStatement.{u} E k) :
    RowSliceWindowHessianStatement.{u} E k :=
  rowSliceWindowHessian_of_children (rowSliceWindowDefectLimit_of_children hmeas hintg)

/-- **`RowSliceWindowGramStatement`**, closed over the measure and integrand children. -/
theorem rowSliceWindowGram_of_chartChildren {k : ℕ}
    (hmeas : RowSliceChartMeasureStatement.{u} E k)
    (hintg : RowSliceChartIntegrandStatement.{u} E k) :
    RowSliceWindowGramStatement.{u} E k :=
  rowSliceWindowGram_of_children (rowSliceWindowDefectLimit_of_children hmeas hintg)

end RicciFlow.Bamler.Structure
