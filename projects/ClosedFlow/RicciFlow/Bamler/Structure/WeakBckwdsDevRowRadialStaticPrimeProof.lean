/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialStaticPrimeKernelProof
import RicciFlow.Bamler.Structure.WeightedStaticRicci
import RicciFlow.Bamler.Structure.SelfsimilarBounds
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-! # (St′) is proved: the end scalar mean at band points, over the gap comparison

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the staticity input of the Claim
`eq_tdrrm_q_bound` (l.5812) and of `Cl_eps_static` (l.5900), by `Prop_inheriting_bounds`
(l.2586, `α₁ = 0`), Cauchy–Schwarz and `Prop_improved_L2` (l.2176).

* `weakBckwdsDevRowRadialEndScalar_of_kernel`: child (Sc),
  `WeakBckwdsDevRowRadialEndScalarStatement`, over child (K),
  `SourceGapWeightedComparisonStatement` (proved, `sourceGapWeightedComparison`).
* `weakBckwdsDevRowRadialEndScalar`, `weakBckwdsDevRowRadialStatic` and
  `weakBckwdsDevRowRadialStatic'`: (Sc), the unprimed (St) and the frozen (St′), proved.

*Route of (Sc).* At a band point `(x, t₁)`, `t₁ = Tⱼ + s`, put `v = t₁ - ηr²` and
`w = t₁ - ηr²/2`. For `t ∈ [v, w]`: the scalar mean `F` of `ν_{x,t₁}` is nondecreasing, so
`F(v) ≤ F(t)`; pointwise `R ≤ n|Ric|²/(2θ) + θ/2` (from `R² ≤ n |Ric|²`); (K) gives
`∫ |Ric|² dν_{x,t₁;t} ≤ C ∫ e^{αf₀} |Ric|² dν_{pⱼ,Tⱼ;t}`; and `Tⱼ - t ≥ ηr²/2`. Integrating over
`[v, w]` and enlarging to the pole band, `(w - v) F(v) ≤ κ Φⱼ + (w - v) θ/2`, where `Φⱼ` is the
weighted pole energy `∫∫ (Tⱼ - t)² |Ric|² e^{αf₀} dν_{pⱼ,Tⱼ}` over the band of tolerance
`ε* = min(1/5, -t₂/2)`. By `IsAlmostSelfsimilar.weighted_static_ricci_sq_time_integrable_and_le`
at the tolerance `δⱼ = max(εⱼ, Dⱼ⁻¹) → 0`, `Φⱼ ≤ √(δⱼ/ε*²) √(C'/ε*) → 0`. With `θ = η r⁻²` this
gives `r² F(v) ≤ η` on late rows.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Integrals against a weighted dominated measure.** If `μ ≤ C · w ν`, then
`∫ h dμ ≤ C ∫ w h dν` for nonnegative integrable `h`, `w h`. -/
theorem integral_le_mul_integral_of_le_withDensity {M : Type*} [MeasurableSpace M]
    {μ ν : Measure M} {C : ℝ} (hC : 0 ≤ C) {wt h : M → ℝ} (hwm : Measurable wt)
    (hhm : Measurable h) (hh0 : ∀ y, 0 ≤ h y) (hw0 : ∀ y, 0 ≤ wt y)
    (hμi : Integrable h μ) (hνi : Integrable (fun y => wt y * h y) ν)
    (hle : μ ≤ ENNReal.ofReal C • ν.withDensity (fun y => ENNReal.ofReal (wt y))) :
    ∫ y, h y ∂μ ≤ C * ∫ y, wt y * h y ∂ν := by
  have hL : ∫⁻ y, ENNReal.ofReal (h y) ∂μ ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (wt y * h y) ∂ν := by
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (h y)
          ∂(ENNReal.ofReal C • ν.withDensity fun y => ENNReal.ofReal (wt y)) :=
          lintegral_mono' hle le_rfl
      _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (h y)
          ∂ν.withDensity fun y => ENNReal.ofReal (wt y) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (wt y) * ENNReal.ofReal (h y) ∂ν := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hwm.ennreal_ofReal hhm.ennreal_ofReal]
          rfl
      _ = _ := by
          congr 1
          apply lintegral_congr
          intro y
          rw [ENNReal.ofReal_mul (hw0 y)]
  rw [← ofReal_integral_eq_lintegral_ofReal hμi (Eventually.of_forall hh0),
    ← ofReal_integral_eq_lintegral_ofReal hνi
      (Eventually.of_forall fun y => mul_nonneg (hw0 y) (hh0 y)),
    ← ENNReal.ofReal_mul hC] at hL
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (integral_nonneg fun y => mul_nonneg (hw0 y) (hh0 y)))).mp hL

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- **(Sc) over (K).** -/
theorem weakBckwdsDevRowRadialEndScalar_of_kernel
    (hKc : SourceGapWeightedComparisonStatement.{u} E) :
    WeakBckwdsDevRowRadialEndScalarStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂ η hη r hr
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hn0 : 0 < Module.finrank ℝ E := NeZero.pos _
  have hnR : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn0
  set B := bandTransportBound (Module.finrank ℝ E) Y (G + 1) with hB
  set α : ℝ := 1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2)) with hαdef
  have hαpos : 0 < α := by rw [hαdef]; positivity
  have hα1 : α < 1 := by
    rw [hαdef, div_lt_one (by positivity)]
    nlinarith
  have hr2pos : 0 < r ^ 2 := pow_pos hr.1 2
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  set lam : ℝ := η * r ^ 2 / 2 with hlamdef
  set Lam : ℝ := η * r ^ 2 with hLamdef
  have hlam : 0 < lam := by rw [hlamdef]; have := hη.1; positivity
  have hLam : lam ≤ Lam := by rw [hlamdef, hLamdef]; linarith
  have hLam1 : Lam ≤ 1 := by rw [hLamdef]; nlinarith [hη.2, hη.1]
  obtain ⟨C, hC, hcomp⟩ := hKc (Y + 1) B lam Lam α hlam hLam ⟨hαpos, hα1⟩
  set es : ℝ := min (1 / 5) (-t₂ / 2) with hesdef
  have hespos : 0 < es := lt_min (by norm_num) (by linarith)
  have hes5 : es ≤ 1 / 5 := min_le_left _ _
  have hest : es ≤ -t₂ / 2 := min_le_right _ _
  have hes1 : es < 1 := by linarith
  have hesinv : 5 ≤ es⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hespos]
    linarith
  set Cw := selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y es with hCw
  set θ : ℝ := η / r ^ 2 with hθdef
  have hθ : 0 < θ := div_pos hη.1 hr2pos
  have hr2θ : r ^ 2 * θ = η := by
    rw [hθdef, mul_div_assoc', mul_comm, mul_div_assoc, div_self hr2pos.ne', mul_one]
  set κ : ℝ := (Module.finrank ℝ E : ℝ) / (2 * θ) * (C / lam ^ 2) with hκdef
  have hκ : 0 ≤ κ := by rw [hκdef]; positivity
  set β : ℝ := η * lam / (2 * r ^ 2 * (κ + 1)) with hβdef
  have hβ : 0 < β := by rw [hβdef]; have := hη.1; positivity
  -- the tolerance `δⱼ = max(εⱼ, Dⱼ⁻¹)`
  set δ : ℕ → ℝ := fun j => max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹
    with hδdef
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ε (L.subsequence (ξ j))) atTop (𝓝 0) :=
      h.tolerance_tendsto.comp hσ
    have h2 : Tendsto (fun j => (D (L.subsequence (ξ j)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (h.window_tendsto.comp hσ)
    simpa only [max_self] using h1.max h2
  have hbt : Tendsto (fun j => Real.sqrt (δ j / es ^ 2) * Real.sqrt (Cw / es) * 1 ^ 2) atTop
      (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => Real.sqrt (d / es ^ 2) * Real.sqrt (Cw / es) * 1 ^ 2) :=
      by fun_prop
    have h0 := (hc.tendsto 0).comp hδt
    simpa only [zero_div, Real.sqrt_zero, zero_mul, Function.comp_def] using h0
  filter_upwards [hbt.eventually (gt_mem_nhds hβ),
    hδt.eventually (gt_mem_nhds (half_pos hespos)),
    (h.window_tendsto.comp hσ).eventually_ge_atTop 6] with j hbj hδj hDj
  intro x s hb
  set i := L.subsequence (ξ j) with hi
  set Xj := X i with hXj
  set T := Xj.time with hT
  have hDj' : 6 ≤ D i := hDj
  have hδj' : δ j < es / 2 := hδj
  have hεpos := h.tolerance_pos i
  have hεδ : ε i ≤ δ j := le_max_left _ _
  have hDδ : (D i)⁻¹ ≤ δ j := le_max_right _ _
  have hδpos : 0 < δ j := hεpos.trans_le hεδ
  have hδ1 : δ j < 1 := by linarith
  have hδinv : 10 ≤ (δ j)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδpos]
    linarith
  have hδD : (δ j)⁻¹ ≤ D i := by
    rw [inv_le_comm₀ hδpos (by linarith)]
    exact hDδ
  have hδt₂ : δ j ≤ -t₂ / 4 := by linarith
  have hks := h.kernel_start i
  have hJ := h.regular i
  have hg := Xj.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflowT : Ioo Xj.kernelStart T ⊆ Xj.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarT : Icc Xj.kernelStart T ⊆ Xj.domain.carrier := hJ.trans Xj.domain.regular_subset
  have ha' : Xj.kernelStart ≤ splittingStart T (δ j) 1 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hss : IsAlmostSelfsimilar Xj.data.S Xj.kernel T (δ j) 1 Xj.data.basepoint :=
    (h.selfsimilar i).mono hεδ hδ1
  have hst : IsAlmostStatic Xj.data.S Xj.kernel T (δ j) 1 Xj.data.basepoint :=
    ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp (h.static i)).mono hεδ hδ1
  -- the scalar floor on the pole band
  have hfloor : ∀ t' ∈ Icc (T - 10) (T - δ j), ∀ z,
      (-1 : ℝ) ≤ metricScalarAt (Xj.data.S.base.metric t') z := by
    intro t' ht' z
    have hh := hst.scalar_lower t' (by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      exact ⟨by linarith only [ht'.1, hδinv], ht'.2⟩) z
    simp only [inv_one, one_pow, mul_one] at hh
    linarith only [hh, hδ1]
  -- the band point
  have hs := hb.1
  set t₁ := T + s with ht₁def
  have ht₁T : t₁ ≤ T := by linarith only [hs.2, ht₂, ht₁def]
  have hTt₁ : T ≤ t₁ + 4 := by linarith only [hs.1, ht₁def]
  have ht₁δ : t₁ ≤ T - δ j := by linarith only [hs.2, ht₁def, hδt₂, ht₂]
  have ht₁4 : T - 6 ≤ t₁ - Lam := by linarith only [hs.1, ht₁def, hLam1]
  set v := splittingEnd t₁ η r with hvdef
  set w := t₁ - lam with hwdef
  have hv : v = t₁ - Lam := by rw [hvdef, hLamdef]; rfl
  have hvw : v < w := by rw [hv, hwdef]; linarith only [hlam, hLam, hlamdef, hLamdef]
  have hwt₁ : w < t₁ := by rw [hwdef]; linarith only [hlam]
  have hksT : Xj.kernelStart ≤ T - 6 := by linarith only [hks, hDj']
  have hksv : Xj.kernelStart ≤ v := by rw [hv]; linarith only [hksT, ht₁4]
  have hanchor : -Y ≤ pointedNashEntropy Xj.data.S.base.metric Xj.kernel (T - 1 ^ 2) T
      Xj.data.basepoint := by
    have h0 : -Y ≤ (X i).entropy := h.entropy i
    rw [one_pow]
    exact h0
  -- (K) at the band point
  have hcompx := hcomp Xj x t₁ hJ (by rw [← hv]; exact hksv) ht₁T hTt₁
    (fun s' hs' z => hfloor s' ⟨by linarith only [hs'.1, ht₁4],
      by linarith only [hs'.2, ht₁δ, hlam]⟩ z)
    (fun s' hs' => by
      have hh := hss.pointedNashEntropy_ge Xj.data.isSolution Xj.isKernel hg ha' le_rfl
        hflowT hcarT hanchor (t := s') (by
          simp only [splittingStart, splittingEnd, one_pow, mul_one]
          exact ⟨by linarith only [hs'.1, ht₁4, hδinv], by linarith only [hs'.2, ht₁δ, hlam]⟩)
      have hh' : -(Y + δ j) ≤ pointedNashEntropy Xj.data.S.base.metric Xj.kernel s' T
          Xj.data.basepoint := hh
      linarith only [hh', hδ1])
    (fun w' hw' hwt' => by
      have hR4 : ∀ z, (-1 : ℝ) ≤ Xj.data.S.scalar (T - 4) z := fun z =>
        hfloor (T - 4) ⟨by linarith only, by linarith only [hδ1]⟩ z
      exact Xj.wassersteinOne_le_of_band hn0 Y (G + 1) (by linarith only [hksT]) hJ
        (h.entropy i) (t := t₁) ⟨by linarith only [hs.1, ht₁def],
          by linarith only [hs.2, ht₁def, ht₂]⟩ hR4
        (fun z => hfloor t₁ ⟨by linarith only [ht₁4, hlam, hLam], ht₁δ⟩ z) x hb.2.2 hw' hwt')
  -- the weighted pole energy
  have hW := hss.weighted_static_ricci_sq_time_integrable_and_le hst Xj.data.isSolution
    Xj.isKernel hg ha' le_rfl hflowT ⟨hespos, hes1⟩ hδj'.le
    ⟨hαpos.le, by rw [hαdef]⟩ hanchor
  dsimp only at hW
  obtain ⟨hΦint, hΦle⟩ := hW
  set Φ : ℝ → ℝ := fun t => ∫ z, (T - t) ^ 2 *
      normSq0S (Xj.data.S.base.metric t) z 2 (metricRicciAt (Xj.data.S.base.metric t) z) *
      Real.exp (α * kernelPotential Xj.data.S.base.metric Xj.kernel t T Xj.data.basepoint z)
        ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel T Xj.data.basepoint t
    with hΦdef
  have hΦnn : ∀ t, 0 ≤ Φ t := fun t => integral_nonneg fun z =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (normSq0S_nonneg _ _ _ _)) (Real.exp_pos _).le
  have hflow1 : Ioo Xj.kernelStart t₁ ⊆ Xj.domain.regular :=
    fun z hz => hJ ⟨hz.1.le, hz.2.le.trans ht₁T⟩
  -- the pointwise bound on `[v, w]`
  have hpt : ∀ t ∈ Icc v w, (∫ z, metricScalarAt (Xj.data.S.base.metric v) z
      ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x v) ≤ κ * Φ t + θ / 2 := by
    intro t ht
    have hat : Xj.kernelStart ≤ t := hksv.trans ht.1
    have htt₁ : t ≤ t₁ := ht.2.trans hwt₁.le
    have htT : t < T := lt_of_le_of_lt ht.2 (hwt₁.trans_le ht₁T)
    have hmono := integral_conjugate_scalar_mono Xj.data.S Xj.data.isSolution
      hflow1 hg Xj.isKernel hksv ht.1 htt₁ ht₁T
      (fun z hz => Xj.domain.regular_subset (hJ ⟨hksv.trans hz.1, hz.2.trans
        (htt₁.trans ht₁T)⟩)) x
    have : IsProbabilityMeasure
        (conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t) :=
      Xj.isKernel.isProbabilityMeasure_conjugate hat htt₁ ht₁T x
    have : IsProbabilityMeasure
        (conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel T Xj.data.basepoint t) :=
      Xj.isKernel.isProbabilityMeasure_conjugate hat htT.le le_rfl Xj.data.basepoint
    set Ric : Xj.data.M → ℝ := fun z => normSq0S (Xj.data.S.base.metric t) z 2
        (metricRicciAt (Xj.data.S.base.metric t) z) with hRicdef
    set ew : Xj.data.M → ℝ := fun z => Real.exp (α *
        kernelPotential Xj.data.S.base.metric Xj.kernel t T Xj.data.basepoint z) with hewdef
    have hRic0 : ∀ z, 0 ≤ Ric z := fun z => normSq0S_nonneg _ _ _ _
    have hew0 : ∀ z, 0 ≤ ew z := fun z => (Real.exp_pos _).le
    have hRs : Continuous (fun z => metricScalarAt (Xj.data.S.base.metric t) z) :=
      (metricScalar_smooth (Xj.data.S.base.metric t)).continuous
    have hAs : Continuous Ric := by
      simpa only [hRicdef, metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (Xj.data.S.base.metric t)
          (metricRicci (Xj.data.S.base.metric t))).continuous
    have hfc : Continuous
        (kernelPotential Xj.data.S.base.metric Xj.kernel t T Xj.data.basepoint) :=
      (kernelPotential_contMDiff Xj.isKernel hat htT le_rfl Xj.data.basepoint).continuous
    have hec : Continuous ew := Real.continuous_exp.comp (continuous_const.mul hfc)
    set cθ : ℝ := (Module.finrank ℝ E : ℝ) / (2 * θ) with hcθ
    have hcθ0 : 0 ≤ cθ := by rw [hcθ]; positivity
    -- `R ≤ n |Ric|²/(2θ) + θ/2`
    have hF1 : (∫ z, metricScalarAt (Xj.data.S.base.metric t) z
          ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t) ≤
        cθ * (∫ z, Ric z ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t) +
          θ / 2 := by
      have hiA : Integrable Ric
          (conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t) :=
        hAs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiR : Integrable (fun z => metricScalarAt (Xj.data.S.base.metric t) z)
          (conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t) :=
        hRs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmono2 : (∫ z, metricScalarAt (Xj.data.S.base.metric t) z
          ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t) ≤
          ∫ z, (cθ * Ric z + θ / 2)
            ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t :=
        integral_mono hiR ((hiA.const_mul cθ).add (integrable_const (θ / 2))) (fun z => by
          have hsq := scalar_sq_le_dim_mul_normSq_ricci (Xj.data.S.base.metric t) z
          have e : cθ * Ric z + θ / 2 =
              ((Module.finrank ℝ E : ℝ) * Ric z + θ ^ 2) / (2 * θ) := by
            rw [hcθ]
            field_simp
          change metricScalarAt (Xj.data.S.base.metric t) z ≤ cθ * Ric z + θ / 2
          rw [e, le_div_iff₀ (by positivity)]
          nlinarith only [sq_nonneg (metricScalarAt (Xj.data.S.base.metric t) z - θ), hsq,
            hθ])
      rw [integral_add (hiA.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hmono2
      exact hmono2
    -- (K): `∫ |Ric|² dν_x ≤ C ∫ e^{αf₀} |Ric|² dν₀`
    have hF2 : (∫ z, Ric z ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x t) ≤
        C * ∫ z, ew z * Ric z
          ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel T Xj.data.basepoint t :=
      integral_le_mul_integral_of_le_withDensity hC.le hec.measurable hAs.measurable
        hRic0 hew0
        (hAs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hec.mul hAs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hcompx t ⟨by rw [← hv]; exact ht.1, ht.2⟩)
    -- `Tⱼ - t ≥ λ`
    have hTt : lam ≤ T - t := by linarith only [ht.2, hs.2, ht₂, hwdef, ht₁def]
    have hF3 : lam ^ 2 * (∫ z, ew z * Ric z
          ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel T Xj.data.basepoint t) ≤
        Φ t := by
      rw [← integral_const_mul]
      apply integral_mono ((continuous_const.mul (hec.mul hAs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
        (((continuous_const.mul hAs).mul hec).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      intro z
      have hsq : lam ^ 2 ≤ (T - t) ^ 2 := pow_le_pow_left₀ hlam.le hTt 2
      have hh := mul_le_mul_of_nonneg_right hsq (mul_nonneg (hew0 z) (hRic0 z))
      change lam ^ 2 * (ew z * Ric z) ≤ (T - t) ^ 2 * Ric z * ew z
      exact hh.trans (le_of_eq (by ring))
    have hlam2 : 0 < lam ^ 2 := pow_pos hlam 2
    have hI : (∫ z, ew z * Ric z
          ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel T Xj.data.basepoint t) ≤
        Φ t / lam ^ 2 := by
      rw [le_div_iff₀ hlam2]
      linarith only [hF3]
    have h1 := hF2.trans (mul_le_mul_of_nonneg_left hI hC.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hcθ0
    have e : cθ * (C * (Φ t / lam ^ 2)) = κ * Φ t := by
      rw [hκdef, hcθ]
      ring
    linarith only [hmono, hF1, h2, e]
  -- integrate over `[v, w]`
  have hsub : Icc v w ⊆ Icc (splittingStart T es 1) (splittingEnd T es 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    intro z hz
    constructor
    · have h5 : v ≥ T - 5 := by rw [hv]; linarith only [hs.1, ht₁def, hLam1]
      linarith only [hz.1, h5, hesinv]
    · linarith only [hz.2, hs.2, ht₁def, hwdef, hlam, hest, ht₂]
  have hΦvw : IntervalIntegrable Φ volume v w :=
    (hΦint.mono_set (by rw [uIcc_of_le hvw.le]; exact hsub)).intervalIntegrable
  have hint := intervalIntegral.integral_mono_on hvw.le intervalIntegrable_const
    ((hΦvw.const_mul κ).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add
    (hΦvw.const_mul κ) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  have hstart_end : splittingStart T es 1 ≤ splittingEnd T es 1 :=
    (splitting_time_order (T := T) hespos hes1 one_pos).1.le
  have hΦmono : (∫ t in v..w, Φ t) ≤
      ∫ t in (splittingStart T es 1)..(splittingEnd T es 1), Φ t := by
    rw [intervalIntegral.integral_of_le hvw.le, intervalIntegral.integral_of_le hstart_end]
    apply setIntegral_mono_set (hΦint.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun t => hΦnn t)
    exact (Ioc_subset_Ioc (hsub ⟨le_rfl, hvw.le⟩).1 (hsub ⟨hvw.le, le_rfl⟩).2).eventuallyLE
  have hbnd := hΦmono.trans hΦle
  have hbj' : Real.sqrt (δ j / es ^ 2) * Real.sqrt (Cw / es) * 1 ^ 2 < β := hbj
  have hwv : w - v = lam := by rw [hv, hwdef, hLamdef, hlamdef]; ring
  rw [hwv] at hint
  -- the final arithmetic
  set Fv := ∫ z, metricScalarAt (Xj.data.S.base.metric v) z
      ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel t₁ x v with hFv
  set bnd := Real.sqrt (δ j / es ^ 2) * Real.sqrt (Cw / es) * 1 ^ 2 with hbnd_def
  have hfin : lam * Fv ≤ κ * bnd + lam * (θ / 2) := by
    have h3 := mul_le_mul_of_nonneg_left hbnd hκ
    linarith only [hint, h3]
  have hκβ : r ^ 2 * κ * β ≤ η * lam / 2 := by
    have hβe : β * (2 * r ^ 2 * (κ + 1)) = η * lam := by
      rw [hβdef]
      exact div_mul_cancel₀ _ (by positivity)
    have h0 : 0 ≤ r ^ 2 * β := by positivity
    nlinarith only [hβe, h0]
  have hκb : r ^ 2 * κ * bnd ≤ r ^ 2 * κ * β :=
    mul_le_mul_of_nonneg_left hbj'.le (by positivity)
  have hkey : lam * (r ^ 2 * Fv) ≤ lam * η := by
    have h3 := mul_le_mul_of_nonneg_left hfin hr2pos.le
    have e : r ^ 2 * (lam * (θ / 2)) = lam * η / 2 := by
      rw [← hr2θ]
      ring
    have e2 : r ^ 2 * (κ * bnd + lam * (θ / 2)) = r ^ 2 * κ * bnd + r ^ 2 * (lam * (θ / 2)) := by
      ring
    have e3 : lam * (r ^ 2 * Fv) = r ^ 2 * (lam * Fv) := by ring
    rw [e3]
    linarith only [h3, e, e2, hκb, hκβ]
  exact le_of_mul_le_mul_left hkey hlam

variable (E) in
/-- **Child (Sc) is proved.** -/
theorem weakBckwdsDevRowRadialEndScalar : WeakBckwdsDevRowRadialEndScalarStatement.{u} E :=
  weakBckwdsDevRowRadialEndScalar_of_kernel (sourceGapWeightedComparison.{u} E)

variable (E) in
/-- **The unprimed (St) is proved.** -/
theorem weakBckwdsDevRowRadialStatic : WeakBckwdsDevRowRadialStaticStatement.{u} E :=
  weakBckwdsDevRowRadialStatic_of_endScalar (weakBckwdsDevRowRadialEndScalar.{u} E)

variable (E) in
/-- **(St′) is proved** (`WeakBckwdsDevRowRadialStaticStatement'`, frozen in
`WeakBckwdsDevRowRadialRadiusFloorPrime.lean`). -/
theorem weakBckwdsDevRowRadialStatic' : WeakBckwdsDevRowRadialStaticStatement'.{u} E :=
  weakBckwdsDevRowRadialStatic'_of_children (weakBckwdsDevRowRadialEndScalar.{u} E)

end RicciFlow.Bamler.Structure
