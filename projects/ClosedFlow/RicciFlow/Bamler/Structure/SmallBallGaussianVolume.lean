/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverse
import RicciFlow.Bamler.Structure.SmallBallGaussianVolumeGeometry
import RicciFlow.Analysis.Heat.ChartBlowupVolume
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # Rescaled integrals over small balls are Euclidean in the limit

We prove `SmallBallGaussianVolumeStatementU` (`ChartKernelGaussianUniverse.lean`) and hence
`SmallBallGaussianVolumeStatement` (`ChartKernelGaussianAsymptotics.lean`), the geometric child of
Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit` (c), l.5317–5325.

Fix `L` with `‖L w‖² = g_t(p)(w, w)` and write `e = extChartAt (𝓡 m) p`,
`z_τ(y) = e(p) + √τ L⁻¹ y`. For small `τ` the ball `B_{g(t-τ)}(p, R√τ)` lies in the compact set
`e⁻¹ z_τ(B̄(0, R + 1))` inside the chart (`chartBlowupDistance`), so its integral is a chart
integral against the model Haar measure with the chart density of `g(t-τ)`
(`setIntegral_eq_chart_modelHaar`). The change of variables `w = z_τ(y)` gives
`τ^{-m/2} ∫_B F(d/√τ) dg(t-τ) = |det L|⁻¹ ∫ G_τ(z_τ y) dy`. Dominated convergence applies: the
integrand vanishes for `‖y‖ > R + 1`, is bounded, and tends to `ρ_t(p) F(‖y‖) 1_{‖y‖<R}` off the
null sphere `‖y‖ = R` (`eventually_blowup_distance_bounds`, `eventually_blowup_density_close`).
Finally `|det L|⁻¹ ρ_t(p) · modelHaar = Lebesgue` (`chartDensity_mul_setIntegral_modelHaar`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **A ball inside a compact chart set is a chart integral.** -/
theorem setIntegral_eq_chart_modelHaar {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g' : SmoothRiemannianMetric (𝓡 m) M) (p : M) {K S : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (extChartAt (𝓡 m) p).source) (hS : MeasurableSet S)
    (hSK : S ⊆ K) {f : M → ℝ} (hf : Measurable f) :
    ∫ q in S, f q ∂riemannianVolumeMeasure (𝓡 m) M g' =
      ∫ w, (extChartAt (𝓡 m) p).target.indicator (fun w =>
        chartDensity g' p ((extChartAt (𝓡 m) p).symm w) *
          S.indicator f ((extChartAt (𝓡 m) p).symm w)) w
        ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
  rw [← integral_indicator hS]
  have hz : ∀ x, x ∉ K → S.indicator f x = 0 :=
    fun x hx => indicator_of_notMem (fun h => hx (hSK h)) _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g' p hK
    (by rw [← extChartAt_source (I := 𝓡 m)]; exact hKs)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [integral_chart_ae g' p _ (hf.indicator hS).aestronglyMeasurable]
  rw [integral_indicator (measurableSet_extChartAt_target p)]

/-- **Measurability of a chart pullback.** -/
theorem measurable_chart_pullback {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (p : M) {ψ : M → ℝ}
    (hψ : ContinuousOn (fun w => ψ ((extChartAt (𝓡 m) p).symm w)) (extChartAt (𝓡 m) p).target)
    {φ : M → ℝ} (hφ : Measurable φ) :
    Measurable ((extChartAt (𝓡 m) p).target.indicator (fun w =>
      ψ ((extChartAt (𝓡 m) p).symm w) * φ ((extChartAt (𝓡 m) p).symm w))) := by
  have ht : MeasurableSet (extChartAt (𝓡 m) p).target :=
    (isOpen_extChartAt_target p).measurableSet
  refine measurable_of_restrict_of_restrict_compl ht ?_ ?_
  · have h1 : Continuous ((extChartAt (𝓡 m) p).target.domRestrict (extChartAt (𝓡 m) p).symm) :=
      (continuousOn_extChartAt_symm p).domRestrict
    have heq : (extChartAt (𝓡 m) p).target.domRestrict ((extChartAt (𝓡 m) p).target.indicator
        (fun w => ψ ((extChartAt (𝓡 m) p).symm w) * φ ((extChartAt (𝓡 m) p).symm w))) =
        fun w : (extChartAt (𝓡 m) p).target =>
          ψ ((extChartAt (𝓡 m) p).symm w) * φ ((extChartAt (𝓡 m) p).symm w) := by
      ext ⟨w, hw⟩
      exact indicator_of_mem hw _
    rw [heq]
    exact hψ.domRestrict.measurable.mul (hφ.comp h1.measurable)
  · have heq : ((extChartAt (𝓡 m) p).target)ᶜ.domRestrict ((extChartAt (𝓡 m) p).target.indicator
        (fun w => ψ ((extChartAt (𝓡 m) p).symm w) * φ ((extChartAt (𝓡 m) p).symm w))) =
        fun _ => 0 := by
      ext ⟨w, hw⟩
      exact indicator_of_notMem hw _
    rw [heq]
    exact measurable_const

/-- The arithmetic of the distance limit. -/
theorem blowup_ratio_close {a D δ ε B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) (_hB : 0 < B)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδε : 2 * δ * B < ε)
    (h1 : (1 + δ)⁻¹ * a ≤ D) (h2 : D ≤ (1 + δ)⁻¹⁻¹ * a) : |D - a| < ε := by
  rw [inv_inv] at h2
  have h1' : a ≤ (1 + δ) * D := by
    rwa [inv_mul_le_iff₀ (by linarith)] at h1
  rw [abs_sub_lt_iff]
  have hδa : δ * a ≤ δ * B := mul_le_mul_of_nonneg_left haB hδ0.le
  constructor
  · nlinarith
  · have e1 : a - D ≤ δ * D := by linarith
    have e2 : δ * D ≤ δ * ((1 + δ) * a) := mul_le_mul_of_nonneg_left h2 hδ0.le
    have e3 : δ * ((1 + δ) * a) ≤ 2 * δ * B := by nlinarith
    linarith

/-- **Headline (universe-polymorphic): the small-ball volume asymptotics.** -/
theorem smallBallGaussianVolumeU : SmallBallGaussianVolumeStatementU.{u} := by
  intro m hm M _ _ _ _ _ g J hRF t ht p F hF R
  rcases le_or_gt R 0 with hR | hR
  · have hball : ∀ τ : ℝ, riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ) = ∅ := by
      intro τ
      ext q
      simp only [mem_empty_iff_false, iff_false]
      intro hq
      have h0 : R * Real.sqrt τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hR (Real.sqrt_nonneg _)
      have hq' : riemannianEDistOf (g (t - τ)) p q < ENNReal.ofReal (R * Real.sqrt τ) := hq
      rw [ENNReal.ofReal_of_nonpos h0] at hq'
      exact ENNReal.not_lt_zero hq'
    have hB : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R = ∅ := Metric.ball_eq_empty.mpr hR
    simp only [hball, hB, Measure.restrict_empty, integral_zero_measure, mul_zero]
    exact tendsto_const_nhds
  have _ : BorelSpace M := ⟨rfl⟩
  -- the final normalisation, in the standard measurable structure
  obtain ⟨L, hL⟩ := exists_blowupIsometry (g t) p
  have hfin := chartDensity_mul_setIntegral_modelHaar (g t) p L hL
    (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R) (fun y => F ‖y‖)
  rw [← hfin]
  -- from now on, the Borel structure of the model Haar measure
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  have hL' : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w := by
    intro w
    rw [hL, inner_eq_chartGramForm (g t) p (mem_chart_source _ p) w, mfderiv_extChartAt_self]
    rfl
  -- a closed time window inside `J`
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.mp ht
  set c := t - ε / 2 with hc
  set d := t + ε / 2 with hd
  have hct : c < t := by rw [hc]; linarith
  have htd : t < d := by rw [hd]; linarith
  have hcd : c ≤ d := (hct.trans htd).le
  have hIJ : Icc c d ⊆ J := fun x hx => hεJ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hc, hd])
  have hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g :=
    (hRF.locallySmooth c (hIJ ⟨le_rfl, hcd⟩) d (hIJ ⟨hcd, le_rfl⟩) hcd).metricFamilySmoothOn hcd
  have hgeo := fun (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) =>
    eventually_blowup_distance_bounds hcd hsm hct htd p L hL' hκ0 hκ1 (R + 2)
  have hden := fun (η : ℝ) (hη : 0 < η) =>
    eventually_blowup_density_close hcd hsm hct htd p L (R + 2) hη
  have hT : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R + 2 →
      extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y ∈ (extChartAt (𝓡 m) p).target :=
    (hgeo (1 / 2) (by norm_num) (by norm_num)).mono fun τ h y hy => (h y hy).1
  have hcov : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
      ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R + 1 ∧
        (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y) = q := by
    obtain ⟨τ₁, hτ₁, h⟩ := chartBlowupDistance m hm g J hRF t ht p L hL R 1 one_pos
    filter_upwards [Ioo_mem_nhdsGT hτ₁] with τ hτ q hq
    obtain ⟨y, hy, hyq, -⟩ := h τ hτ.1 hτ.2 q hq
    exact ⟨y, hy, hyq⟩
  -- continuity of the distance
  have hdcont (s : ℝ) : Continuous fun q => riemannianEDistOf (g s) p q := by
    unfold riemannianEDistOf
    exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (g s) p
  have hSm (τ : ℝ) : MeasurableSet (riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ)) :=
    (isOpen_lt (hdcont (t - τ)) continuous_const).measurableSet
  have hfm (τ : ℝ) : Measurable fun q =>
      F ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ) :=
    hF.measurable.comp (((hdcont (t - τ)).measurable.ennreal_toReal).div_const _)
  -- the chart integrand
  obtain ⟨G, hG⟩ : ∃ G : ℝ → EuclideanSpace ℝ (Fin m) → ℝ, G = fun τ w =>
      (extChartAt (𝓡 m) p).target.indicator (fun w =>
        chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm w) *
          (riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ)).indicator
            (fun q => F ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ))
            ((extChartAt (𝓡 m) p).symm w)) w := ⟨_, rfl⟩
  set detL := |(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det| with hdetL
  set ρ₀ := chartDensity (g t) p p with hρ₀
  -- the integrand vanishes off the rescaled ball
  have hsupp : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin m),
      G τ (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y) ≠ 0 →
        ‖y‖ ≤ R + 1 ∧ (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)
          ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ) ∧
          extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y ∈ (extChartAt (𝓡 m) p).target := by
    filter_upwards [hcov, hT, self_mem_nhdsWithin] with τ hc' hT' hτ y hy
    have hτ0 : 0 < τ := hτ
    have hzt : extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y ∈ (extChartAt (𝓡 m) p).target := by
      by_contra h
      apply hy
      rw [hG]
      exact indicator_of_notMem h _
    have hS : (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)
        ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ) := by
      by_contra h
      apply hy
      rw [hG]
      simp only [indicator_of_mem hzt, indicator_of_notMem h, mul_zero]
    obtain ⟨y', hy', hyq⟩ := hc' _ hS
    have hzt' := hT' y' (by linarith)
    have heq : extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y' =
        extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y := by
      rw [← (extChartAt (𝓡 m) p).right_inv hzt', hyq, (extChartAt (𝓡 m) p).right_inv hzt]
    have hyy : y' = y := by
      have h1 := add_left_cancel heq
      have h2 := smul_right_injective _ (Real.sqrt_pos.mpr hτ0).ne' h1
      exact L.symm.injective h2
    exact ⟨hyy ▸ hy', hS, hzt⟩
  -- the representation
  have hRep : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      detL⁻¹ * ∫ y, G τ (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)
          ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) =
        (τ ^ ((m : ℝ) / 2))⁻¹ *
          ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
            F ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
            ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) := by
    filter_upwards [hcov, hT, self_mem_nhdsWithin] with τ hc' hT' hτ
    have hτ0 : 0 < τ := hτ
    have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
    set K := (fun y => (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))
      '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 1) with hK
    have hzc : Continuous fun y : EuclideanSpace ℝ (Fin m) =>
        extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y :=
      by fun_prop
    have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin m) =>
        extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)
        (Metric.closedBall 0 (R + 1)) (extChartAt (𝓡 m) p).target := by
      intro y hy
      exact hT' y (by rw [mem_closedBall_zero_iff] at hy; linarith)
    have hKc : IsCompact K :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((continuousOn_extChartAt_symm p).comp hzc.continuousOn hmaps)
    have hKs : K ⊆ (extChartAt (𝓡 m) p).source := by
      rintro _ ⟨y, hy, rfl⟩
      exact (extChartAt (𝓡 m) p).map_target (hmaps hy)
    have hSK : riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ) ⊆ K := by
      intro q hq
      obtain ⟨y, hy, hyq⟩ := hc' q hq
      exact ⟨y, mem_closedBall_zero_iff.mpr hy, hyq⟩
    have hpow : Real.sqrt τ ^ m = τ ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
      congr 1
      ring
    have hcv := integral_eq_smul_blowup (modelHaar (E := EuclideanSpace ℝ (Fin m))) (G τ)
      (extChartAt (𝓡 m) p p) L hsq
    rw [finrank_euclideanSpace_fin, hpow, ← hdetL] at hcv
    have hchart := setIntegral_eq_chart_modelHaar (g (t - τ)) p hKc hKs (hSm τ) hSK (hfm τ)
    rw [hchart]
    have hGτ : G τ = fun w => (extChartAt (𝓡 m) p).target.indicator (fun w =>
        chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm w) *
          (riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ)).indicator
            (fun q => F ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ))
            ((extChartAt (𝓡 m) p).symm w)) w := by rw [hG]
    rw [← hGτ, hcv]
    have hp : 0 < τ ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hτ0 _
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  -- the distance ratio converges
  have hDlim : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R + 2 →
      Tendsto (fun τ => (riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
        (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))).toReal / Real.sqrt τ)
        (𝓝[>] 0) (𝓝 ‖y‖) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro η hη
    set δ := min 1 (η / (4 * (R + 3))) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδη : 2 * δ * (R + 3) < η := by
      have : δ ≤ η / (4 * (R + 3)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have hκ0 : 0 < (1 + δ)⁻¹ := by positivity
    have hκ1 : (1 + δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    filter_upwards [hgeo _ hκ0 hκ1] with τ h
    obtain ⟨-, h1, h2, -⟩ := h y hy
    rw [Real.dist_eq]
    exact blowup_ratio_close (norm_nonneg y) (hy.trans (by linarith)) (by linarith) hδ0 hδ1
      hδη h1 h2
  -- the density converges
  have hρlim : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R + 2 →
      Tendsto (fun τ => chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
        (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))) (𝓝[>] 0) (𝓝 ρ₀) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hden η hη] with τ h
    rw [Real.dist_eq]
    exact h y hy
  -- dominated convergence
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hF.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hR.le⟩)
  have hρ0 : 0 ≤ ρ₀ := Real.sqrt_nonneg _
  have hLim : Tendsto (fun τ => ∫ y, G τ (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)
      ∂(modelHaar (E := EuclideanSpace ℝ (Fin m)))) (𝓝[>] 0)
      (𝓝 (∫ y, ρ₀ * (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator
        (fun y => F ‖y‖) y ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (ρ₀ + 1) * C * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 1)).indicator
        (fun _ => (1 : ℝ)) y) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun τ => ?_
      have hzc : Continuous fun y : EuclideanSpace ℝ (Fin m) =>
          extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y :=
        by fun_prop
      have hψ : ContinuousOn (fun w => chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm w))
          (extChartAt (𝓡 m) p).target :=
        (chartDensity_continuousOn (g (t - τ)) p).comp (continuousOn_extChartAt_symm p)
          (fun w hw => extChartAt_symm_mem_trivializationAt_baseSet p hw)
      have hGm : Measurable (G τ) := by
        rw [hG]
        exact measurable_chart_pullback p hψ ((hfm τ).indicator (hSm τ))
      exact (hGm.comp hzc.measurable).aestronglyMeasurable
    · filter_upwards [hsupp, hden 1 one_pos] with τ hs hd
      refine Eventually.of_forall fun y => ?_
      by_cases h0 : G τ (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y) = 0
      · rw [h0, norm_zero]
        refine mul_nonneg (by positivity) ?_
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      obtain ⟨hy, hS, hzt⟩ := hs y h0
      have hval : G τ (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y) =
          chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) *
          F ((riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))).toReal / Real.sqrt τ) := by
        rw [hG]
        simp only [indicator_of_mem hzt, indicator_of_mem hS]
      rw [hval, indicator_of_mem (mem_closedBall_zero_iff.mpr hy), mul_one, norm_mul]
      have hdn : ‖chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))‖ ≤ ρ₀ + 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by unfold chartDensity; exact Real.sqrt_nonneg _)]
        have := hd y (by linarith)
        rw [abs_lt] at this
        linarith [this.2]
      have hτ0 : 0 < Real.sqrt τ := by
        by_contra hneg
        have h0' : Real.sqrt τ = 0 := le_antisymm (not_lt.mp hneg) (Real.sqrt_nonneg _)
        have hS' : riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) <
            ENNReal.ofReal (R * Real.sqrt τ) := hS
        rw [h0', mul_zero, ENNReal.ofReal_zero] at hS'
        exact ENNReal.not_lt_zero hS'
      have hFb : ‖F ((riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))).toReal / Real.sqrt τ)‖ ≤ C := by
        refine hC _ ⟨by positivity, ?_⟩
        have hS' : riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) <
            ENNReal.ofReal (R * Real.sqrt τ) := hS
        have := ENNReal.toReal_lt_of_lt_ofReal hS'
        rw [div_le_iff₀ hτ0]
        linarith
      exact mul_le_mul hdn hFb (norm_nonneg _) (by positivity)
    · refine Integrable.const_mul ?_ _
      exact (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator
        measurableSet_closedBall
    · have hsph : (modelHaar (E := EuclideanSpace ℝ (Fin m)))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) R) = 0 :=
        Measure.addHaar_sphere _ _ _
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsph] with y hy
      rw [mem_sphere_zero_iff_norm] at hy
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · -- inside the ball
        rw [indicator_of_mem (mem_ball_zero_iff.mpr hlt)]
        set κ := (‖y‖ + R) / (2 * R) with hκ
        have hκ0 : 0 < κ := by positivity
        have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; linarith
        have hyR : κ⁻¹ * ‖y‖ < R := by
          rw [inv_mul_lt_iff₀ hκ0, hκ]
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          nlinarith [norm_nonneg y]
        have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
            chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
              (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) *
            F ((riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
              (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))).toReal / Real.sqrt τ) =
              G τ (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y) := by
          filter_upwards [hgeo κ hκ0 hκ1, self_mem_nhdsWithin] with τ h hτ
          have hτ0 : 0 < τ := hτ
          obtain ⟨hzt, -, h2, hfin'⟩ := h y (by linarith)
          have hS : (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)
              ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ) := by
            have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
            have h3 := h2.trans_lt hyR
            rw [div_lt_iff₀ hsq] at h3
            change riemannianEDistOf (g (t - τ)) p _ < _
            rw [← ENNReal.ofReal_toReal hfin']
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h3
          rw [hG]
          simp only [indicator_of_mem hzt, indicator_of_mem hS]
        refine Tendsto.congr' hev ?_
        exact (hρlim y (by linarith)).mul ((hF.tendsto _).comp (hDlim y (by linarith)))
      · -- outside the ball
        rw [indicator_of_notMem (by rw [mem_ball_zero_iff]; linarith), mul_zero]
        set κ := (R + ‖y‖) / (2 * ‖y‖) with hκ
        have hy0 : 0 < ‖y‖ := hR.trans hgt
        have hκ0 : 0 < κ := by positivity
        have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; linarith
        have hyR : R < κ * ‖y‖ := by
          rw [hκ, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          nlinarith
        have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (0 : ℝ) =
            G τ (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y) := by
          filter_upwards [hsupp, hgeo κ hκ0 hκ1, self_mem_nhdsWithin] with τ hs h hτ
          have hτ0 : 0 < τ := hτ
          by_contra h0
          obtain ⟨hy1, hS, -⟩ := hs y (Ne.symm h0)
          obtain ⟨-, h1, -, -⟩ := h y (by linarith)
          have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
          have hS' : riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
              (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) <
              ENNReal.ofReal (R * Real.sqrt τ) := hS
          have h3 := ENNReal.toReal_lt_of_lt_ofReal hS'
          have h4 : (riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
              (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))).toReal / Real.sqrt τ < R := by
            rw [div_lt_iff₀ hsq]; linarith
          linarith
        exact tendsto_const_nhds.congr' hev
  -- assembly
  have hlimval : (∫ y, ρ₀ * (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator
      (fun y => F ‖y‖) y ∂(modelHaar (E := EuclideanSpace ℝ (Fin m)))) =
      ρ₀ * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, F ‖y‖
        ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
    rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet]
  have h := hLim.const_mul detL⁻¹
  rw [hlimval, ← mul_assoc] at h
  exact h.congr' hRep

/-- **Headline: the small-ball volume asymptotics.** -/
theorem smallBallGaussianVolume : SmallBallGaussianVolumeStatement :=
  smallBallGaussianVolumeStatement_of_U smallBallGaussianVolumeU

end RicciFlow.Bamler.Structure
