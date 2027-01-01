/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioRadialMass
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioExtension
import RicciFlow.Bamler.Structure.AlmostConeSliceEquicontinuityProof
import RicciFlow.Bamler.Structure.HamiltonChartAssembly
import RicciFlow.Bamler.Structure.IntervalSelfsimilarEntropy
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonPacking
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioLocalLowerAlgebra
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioLocalLowerBall

/-! # The radial local lower bound of RowRadiusRatio′, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(line 5827, "locally smooth convergence `qᵢ → q∞`").

`codimTwoTdrrmRatioRadialLocalLower` proves `CodimTwoTdrrmRatioRadialLocalLowerStatementGen`
(`CodimTwoTdrrmRowRadiusRatioRadialMass.lean`). Fix `z` with `q∞(z) > 0`, `r > 0` and
`ε = q∞(z)/16`.

* At `t' = Tᵢ - s` the scale-one radial functions converge to `q∞` near `z`
  (`FunctionLimit.exists_nhds_abs_sub_le`): `|q^{(1)}ᵢ(t', chartᵢ w) - q∞(z)| ≤ ε` on a
  neighbourhood `V` of `z`.
* `SliceConvergence.chart_spacetime_data` (with the proved chart cores) makes the kernel and the
  coordinates, read through `chartᵢ ∘ c.symm` on `(-ρ₀, ρ₀) × U`, uniformly smooth, with a
  kernel floor `c₀`; hence they are uniformly bounded and Lipschitz in time.
* `potential_lower_real` bounds `q^{(r)}ᵢ(t, x)` below by `q^{(1)}ᵢ(t', x)` minus
  `O(t' - t)`, the modulus of `a ↦ a log(4πa)` at `s`, and `4s |𝒩(1) - 𝒩(r²)|`; it uses
  `𝒩(r²) ≤ 0` (`pointedNashEntropy_nonpos`). The pinching `|𝒩(1) - 𝒩(r²)| → 0` is
  `IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le_on_interval`.
* The ball `B_{g_t}(x'ᵢ, ρ)` lies in `B_{g_{t'}}(x'ᵢ, 2ρ)` (distance distortion under the
  curvature-radius floor, `riemannianBallOf_half_subset_of_curvDerivNorm_le`), and that ball
  lies in `chartᵢ '' U₀` (`SliceConvergence.eventually_ball_subset_image`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The radial local lower bound child of RowRadiusRatio′, proved.** -/
theorem codimTwoTdrrmRatioRadialLocalLower {n : ℕ} :
    CodimTwoTdrrmRatioRadialLocalLowerStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq
    z hqz r hr
  have hd : n = Module.finrank ℝ E := hdim.symm
  set ε : ℝ := q z / 16 with hεdef
  have hε : 0 < ε := by positivity
  have hφ' : StrictMono (fun i => φ (σ i)) := hRC.1.comp hσ
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  -- the neighbourhood where the scale-one radial functions are `ε`-close to `q∞(z)`
  obtain ⟨V, hV, hVev⟩ := hq.exists_nhds_abs_sub_le z hε
  -- the chart at `z`
  set c := chartAt (EuclideanSpace ℝ (Fin n)) z with hcdef
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-s) n) :=
    chart_mem_atlas _ z
  have hzs : z ∈ c.source := mem_chart_source _ z
  have hcz : c z ∈ c.target := c.map_source hzs
  have hVc : c.symm ⁻¹' V ∩ c.target ∈ 𝓝 (c z) := by
    refine inter_mem ((c.continuousAt_symm hcz).preimage_mem_nhds ?_)
      (c.open_target.mem_nhds hcz)
    rwa [c.left_inv hzs]
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hVc
  -- the coordinate sets
  set U : Set (EuclideanSpace ℝ (Fin n)) := ball (c z) (a / 2) with hUdef
  set Q : Set (EuclideanSpace ℝ (Fin n)) := closedBall (c z) (a / 4) with hQdef
  set U₀ : Set (MetricFlow.SliceManifold R.flow (-s) n) := c.source ∩ c ⁻¹' ball (c z) (a / 4)
    with hU₀def
  have hcl : closure U = closedBall (c z) (a / 2) := closure_ball _ (by positivity)
  have hUc : IsCompact (closure U) := by rw [hcl]; exact isCompact_closedBall _ _
  have hUt : closure U ⊆ c.target := by
    rw [hcl]
    exact fun v hv => (hball (closedBall_subset_ball (by linarith) hv)).2
  have hQU : Q ⊆ U := closedBall_subset_ball (by linarith)
  have hQt : Q ⊆ c.target := hQU.trans (subset_closure.trans hUt)
  have hU₀o : IsOpen U₀ := c.isOpen_inter_preimage isOpen_ball
  have hzU₀ : z ∈ U₀ := ⟨hzs, mem_ball_self (by positivity)⟩
  have hKc : IsCompact (c.symm '' Q) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hQt)
  have hU₀K : U₀ ⊆ c.symm '' Q := fun w hw => ⟨c w, ball_subset_closedBall hw.2, c.left_inv hw.1⟩
  -- the space-time chart data
  obtain ⟨ρ₀, hρ₀, -, hband, -, -, hKs, ⟨c₀, hc₀, hfloor⟩, hYs⟩ :=
    L.chart_spacetime_data (parabolicInteriorChartBound E) (parabolicInteriorChartBoundConjugate E)
      (ricciFlowChartMetricFamilyBound E) htol hsplitY hφ' (by linarith : -s < 0) hd hcA
      isOpen_ball hUc hUt
  -- uniform bounds and time-Lipschitz bounds on `[-b, b] × Q`
  set b : ℝ := ρ₀ / 2 with hbdef
  have hb : 0 < b := half_pos hρ₀
  have hbQ : Icc (-b) b ×ˢ Q ⊆ Ioo (-ρ₀) ρ₀ ×ˢ U :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) hQU
  have hWo : IsOpen (Ioo (-ρ₀) ρ₀ ×ˢ U) := isOpen_Ioo.prod isOpen_ball
  obtain ⟨CK, hCK⟩ :=
    EventuallyUniformlySmoothOn.exists_time_lipschitz hWo hKs (isCompact_closedBall _ _) hbQ
  have hYl := fun j =>
    EventuallyUniformlySmoothOn.exists_time_lipschitz hWo (hYs j) (isCompact_closedBall _ _) hbQ
  choose Cyf hCyf using hYl
  set Cy : ℝ := ∑ j, |Cyf j| with hCydef
  have hCy : ∀ j, Cyf j ≤ Cy := fun j => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |Cyf j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  have hYev := eventually_all.2 hCyf
  -- the pinching of the pole entropies between the scales `1` and `r`
  set m : ℝ := (Module.finrank ℝ E : ℝ) with hmdef
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set εN : ℝ := min (min 1 (r ^ 2)) (min (r ^ 2)⁻¹ (ε / (4 * s))) with hεNdef
  have hεN : 0 < εN := lt_min (lt_min one_pos hr2) (lt_min (inv_pos.mpr hr2) (by positivity))
  have hεN1 : εN ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεNr : εN ≤ r ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεNri : εN ≤ (r ^ 2)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hεNs : εN ≤ ε / (4 * s) := (min_le_right _ _).trans (min_le_right _ _)
  have hNashX : ∀ᶠ j in atTop,
      |pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - 1) (X j).T (X j).p -
        pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - r ^ 2) (X j).T (X j).p| ≤
        εN := by
    filter_upwards [hss, hδ.eventually (gt_mem_nhds (selfsimilarEntropyThreshold_pos Y hεN))]
      with j hj hδj
    have hanchor : -Y ≤ pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - 1 ^ 2)
        (X j).T (X j).p := by
      rw [one_pow]
      exact (X j).entropy
    have h1 : (1 : ℝ) ∈ Icc (εN * 1 ^ 2) (εN⁻¹ * 1 ^ 2) := by
      rw [one_pow, mul_one, mul_one]
      exact ⟨hεN1, (one_le_inv₀ hεN).mpr hεN1⟩
    have h2 : r ^ 2 ∈ Icc (εN * 1 ^ 2) (εN⁻¹ * 1 ^ 2) := by
      rw [one_pow, mul_one, mul_one]
      exact ⟨hεNr, (le_inv_comm₀ hεN hr2).mp hεNri⟩
    exact hj.pointedNashEntropy_oscillation_le_on_interval (X j).interval (X j).regular
      (X j).flow (X j).kernel hεN hδj.le hanchor h1 h2
  have hNonpos : ∀ᶠ i in atTop, pointedNashEntropy (X (φ (σ (χ i)))).S.base.metric
      (X (φ (σ (χ i)))).K ((X (φ (σ (χ i)))).T - r ^ 2) (X (φ (σ (χ i)))).T
      (X (φ (σ (χ i)))).p ≤ 0 := by
    filter_upwards [CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (r ^ 2 + 1)]
      with i hi
    set Z := (X (φ (σ (χ i)))).toLimitRow with hZ
    have hτ : r ^ 2 ∈ Ioc 0 (Z.T - splittingStart Z.T Z.tolerance 1) :=
      ⟨hr2, by
        change r ^ 2 ≤ (X (φ (σ (χ i)))).T -
          splittingStart (X (φ (σ (χ i)))).T (X (φ (σ (χ i)))).tolerance 1
        linarith⟩
    exact pointedNashEntropy_nonpos Z.S Z.isSolutionOn Z.heatKernel Z.locallySmooth le_rfl
      Z.regularSlab Z.window hτ Z.p
  -- the modulus of `a ↦ a log (4πa)` at `s`
  have hcont : ContinuousAt (fun x : ℝ => x * Real.log (4 * Real.pi * x)) s :=
    continuousAt_id.mul ((continuousAt_const.mul continuousAt_id).log
      (mul_pos (mul_pos four_pos Real.pi_pos) hs).ne')
  set εh : ℝ := ε / (2 * |m| + 1) with hεhdef
  have hεh : 0 < εh := by positivity
  have hm2 : 2 * |m| * εh ≤ ε := by
    rw [hεhdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg m]
  obtain ⟨τh, hτh, hh⟩ := Metric.continuousAt_iff.mp hcont εh hεh
  -- the curvature-radius floor and the ball capture
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower {z} isCompact_singleton
  obtain ⟨Rb, hRb, hcap⟩ := L.eventually_ball_subset_image hd z hU₀o hzU₀ hKc hU₀K
  -- the constants
  set Kc : ℝ := (r₀ / 2)⁻¹ ^ 2 with hKcdef
  set B : ℝ := 4 * (|Real.log c₀| + |Real.log CK|) + 4 * (s + 1) * |CK| / c₀ +
    2 * (codimTwoSplitDim n : ℕ) * Cy ^ 2 with hBdef
  have hB : 0 ≤ B := by positivity
  set τ₂ : ℝ := min (min (b / 2) (1 / 2)) (min (min (τh / 4) (ε / (2 * (B + 1))))
    (min ((r₀ / 2) ^ 2 / 2) (1 / (4 * (m ^ 2 * Kc) + 1)))) with hτ₂def
  have hτ₂ : 0 < τ₂ := by
    refine lt_min (lt_min (by positivity) (by norm_num)) (lt_min (lt_min (by positivity)
      (by positivity)) (lt_min (by positivity) (by positivity)))
  have hτb : τ₂ ≤ b / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ1 : τ₂ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hτh' : τ₂ ≤ τh / 4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτB : τ₂ ≤ ε / (2 * (B + 1)) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτr : τ₂ ≤ (r₀ / 2) ^ 2 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτQ : τ₂ ≤ 1 / (4 * (m ^ 2 * Kc) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set ρ : ℝ := min (Rb / 2) (r₀ / 4) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ, τ₂, hτ₂, ?_⟩
  have hχt := hχ.tendsto_atTop
  filter_upwards [hχt.eventually hCK, hχt.eventually hYev, hχt.eventually hfloor,
    hχt.eventually hband, hχt.eventually hrad, hχt.eventually hcap, hVev,
    hψ.eventually hNashX, hNonpos] with i hiK hiY hiF hiB hiR hiC hiV hiN hiP
  set j := φ (σ (χ i)) with hjdef
  set tp : ℝ := (X j).T + -s with htpdef
  intro t ht x hx
  -- the row data at `j`, restated
  have hiK' : ∀ σ' ∈ Icc (-b) b, ∀ v ∈ Q,
      |(X j).K (X j).p (X j).T (L.chart (χ i) (c.symm v)) (tp + σ')| ≤ CK ∧
      |(X j).K (X j).p (X j).T (L.chart (χ i) (c.symm v)) (tp + σ') -
        (X j).K (X j).p (X j).T (L.chart (χ i) (c.symm v)) (tp + 0)| ≤ CK * |σ'| := hiK
  have hiY' : ∀ a', ∀ σ' ∈ Icc (-b) b, ∀ v ∈ Q,
      |y j a' (tp + σ') (L.chart (χ i) (c.symm v))| ≤ Cyf a' ∧
      |y j a' (tp + σ') (L.chart (χ i) (c.symm v)) -
        y j a' (tp + 0) (L.chart (χ i) (c.symm v))| ≤ Cyf a' * |σ'| := hiY
  have hiF' : ∀ p ∈ Ioo (-ρ₀) ρ₀ ×ˢ U,
      c₀ ≤ (X j).K (X j).p (X j).T (L.chart (χ i) (c.symm p.2)) (tp + p.1) := hiF
  have hiB' : Icc (tp - ρ₀) (tp + ρ₀) ⊆
      Ioo (splittingStart (X j).T (X j).tolerance 1) (splittingEnd (X j).T (X j).tolerance 1) :=
    hiB
  have hiR' : ENNReal.ofReal r₀ ≤ curvatureRadius (X j).S (L.chart (χ i) z) tp := hiR z rfl
  have hiC' : riemannianBallOf ((X j).S.base.metric tp) (L.chart (χ i) z) Rb ⊆
      L.chart (χ i) '' U₀ := hiC
  have hiV' : ∀ w ∈ V,
      |(X j).toLimitRow.radial (y j) tp (L.chart (χ i) w) - q z| ≤ ε := hiV
  have hiN' : |pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - 1) (X j).T (X j).p -
      pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - r ^ 2) (X j).T (X j).p| ≤
      εN := hiN
  have hiP' : pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - r ^ 2) (X j).T
      (X j).p ≤ 0 := hiP
  -- times
  have ht1 : tp - 2 * τ₂ ≤ t := ht.1
  have ht2 : t ≤ tp := ht.2
  have hJ : Icc (tp - 2 * τ₂) tp ⊆ (X j).D.carrier := by
    intro u hu
    exact (X j).toLimitRow.band_subset_carrier
      (Ioo_subset_Icc_self (hiB' ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  -- the ball `B_{g_t}(x'ᵢ, ρ)` lies in a chart image
  have hflowRF : RicciFlow.Geometry.IsRicciFlowOn (X j).S.base.metric (Icc (tp - 2 * τ₂) tp) :=
    ⟨fun c' hc d' hd _ => metricFamilyLocallySmoothOn_of_locallySmoothOn
        (X j).flow.metric_local_extension ((Icc_subset_Icc hc.1 hd.2).trans hJ),
      fun τ hτ x' v w => ((X j).flow.equation τ (hJ hτ) x' v w).mono hJ⟩
  have hcr : IsCurvatureRadius (X j).S (L.chart (χ i) z) tp (r₀ / 2) :=
    isCurvatureRadius_of_lt _ (half_pos hr₀)
      (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le hiR')
  have h2ρr : 2 * ρ ≤ r₀ / 2 := by
    have := min_le_right (Rb / 2) (r₀ / 4)
    linarith
  have h2ρR : 2 * ρ ≤ Rb := by
    have := min_le_left (Rb / 2) (r₀ / 4)
    linarith
  have hRm : ∀ y' ∈ riemannianBallOf ((X j).S.base.metric tp) (L.chart (χ i) z) (2 * ρ),
      ∀ σ' ∈ Icc (tp - 2 * τ₂) tp, curvDerivNorm 0 ((X j).S.base.metric σ') y' ≤ Kc := by
    intro y' hy' σ' hσ'
    have hσ2 : |σ' - tp| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ'.1, hσ'.2]
    exact hcr.2 σ' (hJ hσ') hσ2 y' (lt_of_lt_of_le hy' (ENNReal.ofReal_le_ofReal h2ρr))
  have hQ' : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Kc) * (tp - (tp - 2 * τ₂)) ≤ 1 := by
    have hKc0 : 0 ≤ m ^ 2 * Kc := by positivity
    have e : tp - (tp - 2 * τ₂) = 2 * τ₂ := by ring
    rw [e]
    have h4 : τ₂ * (4 * (m ^ 2 * Kc) + 1) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hτQ
    nlinarith
  have hsub1 := RicciFlow.Geometry.ChartCutoff.riemannianBallOf_half_subset_of_curvDerivNorm_le
    (X j).S.base.metric hflowRF (by linarith : tp - 2 * τ₂ < tp) subset_rfl
    ⟨by linarith, le_rfl⟩ ht (L.chart (χ i) z) (by positivity : (0 : ℝ) ≤ 2 * ρ) hQ' hRm
  have hxρ : x ∈ riemannianBallOf ((X j).S.base.metric t) (L.chart (χ i) z) (2 * ρ / 2) := by
    rw [show 2 * ρ / 2 = ρ by ring]
    exact hx
  obtain ⟨w, hwU₀, hwx⟩ := hiC' (riemannianBallOf_mono _ _ h2ρR (hsub1 hxρ))
  -- the chart coordinates of `x`
  have hvQ : c w ∈ Q := ball_subset_closedBall hwU₀.2
  have hvw : c.symm (c w) = w := c.left_inv hwU₀.1
  have hwV : w ∈ V := by
    have h : c.symm (c w) ∈ V := (hball (ball_subset_ball (by linarith) hwU₀.2)).1
    rwa [hvw] at h
  set σ' : ℝ := t - tp with hσ'def
  have hσ'b : σ' ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
  have h0b : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
  have htt : tp + σ' = t := by rw [hσ'def]; ring
  have hσabs : |σ'| = (X j).T - t - s := by
    rw [abs_of_nonpos (by linarith), hσ'def, htpdef]
    ring
  have hgap : (X j).T - t - s ≤ 2 * τ₂ := by rw [htpdef] at ht1; linarith
  have hgap0 : 0 ≤ (X j).T - t - s := by rw [htpdef] at ht2; linarith
  -- kernel bounds at `x`
  obtain ⟨-, hKl⟩ := hiK' σ' hσ'b (c w) hvQ
  obtain ⟨hK0b, -⟩ := hiK' 0 h0b (c w) hvQ
  rw [hvw, hwx, htt, add_zero] at hKl
  rw [hvw, hwx, add_zero] at hK0b
  have hFt : c₀ ≤ (X j).K (X j).p (X j).T x t := by
    have h := hiF' (σ', c w) ⟨⟨by linarith, by linarith⟩, hQU hvQ⟩
    simpa only [hvw, hwx, htt] using h
  have hF0 : c₀ ≤ (X j).K (X j).p (X j).T x tp := by
    have h := hiF' (0, c w) ⟨⟨by linarith, by linarith⟩, hQU hvQ⟩
    simpa only [hvw, hwx, add_zero] using h
  have hKd : |(X j).K (X j).p (X j).T x t - (X j).K (X j).p (X j).T x tp| ≤
      CK * ((X j).T - t - s) := by rw [← hσabs]; exact hKl
  have hK0le : (X j).K (X j).p (X j).T x tp ≤ CK := (le_abs_self _).trans hK0b
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans hK0b
  -- coordinate bounds at `x`
  have hYt : ∀ a', |y j a' t x| ≤ Cy := by
    intro a'
    have h := (hiY' a' σ' hσ'b (c w) hvQ).1
    rw [hvw, hwx, htt] at h
    exact h.trans (hCy a')
  have hY0 : ∀ a', |y j a' tp x| ≤ Cy := by
    intro a'
    have h := (hiY' a' 0 h0b (c w) hvQ).1
    rw [hvw, hwx, add_zero] at h
    exact h.trans (hCy a')
  have hYd : ∀ a', |y j a' t x - y j a' tp x| ≤ Cy * ((X j).T - t - s) := by
    intro a'
    have h := (hiY' a' σ' hσ'b (c w) hvQ).2
    rw [hvw, hwx, htt, add_zero] at h
    rw [← hσabs]
    exact h.trans (mul_le_mul_of_nonneg_right (hCy a') (abs_nonneg _))
  -- the real estimate
  have key := potential_lower_real (k := codimTwoSplitDim n) m s ((X j).T - t) c₀ CK Cy
    (pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - r ^ 2) (X j).T (X j).p)
    (pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - 1) (X j).T (X j).p)
    ((X j).K (X j).p (X j).T x t) ((X j).K (X j).p (X j).T x tp)
    (fun a' => y j a' t x) (fun a' => y j a' tp x) (by linarith) hs.le hc₀ hFt hF0 hKd
    hYt hY0 hYd hiP'
  beta_reduce at key
  have epot : almostRadialPotential (X j).S.base.metric (X j).K (X j).T r (X j).p (y j) t x =
      4 * ((X j).T - t) * (-Real.log ((X j).K (X j).p (X j).T x t) -
        m / 2 * Real.log (4 * Real.pi * ((X j).T - t)) -
        pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - r ^ 2) (X j).T (X j).p) -
      ∑ a', y j a' t x ^ 2 := rfl
  have erad : (X j).toLimitRow.radial (y j) tp x =
      4 * s * (-Real.log ((X j).K (X j).p (X j).T x tp) - m / 2 * Real.log (4 * Real.pi * s) -
        pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - 1) (X j).T (X j).p) -
      ∑ a', y j a' tp x ^ 2 := by
    have e : (X j).T - tp = s := by rw [htpdef]; ring
    change 4 * ((X j).T - tp) * (-Real.log ((X j).K (X j).p (X j).T x tp) -
        m / 2 * Real.log (4 * Real.pi * ((X j).T - tp)) -
        pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - 1) (X j).T (X j).p) -
      ∑ a', y j a' tp x ^ 2 = _
    rw [e]
  -- the three error terms
  have hE1 : ((X j).T - t - s) * (4 * |Real.log ((X j).K (X j).p (X j).T x tp)| +
      4 * ((X j).T - t) * CK / c₀ + 2 * (codimTwoSplitDim n : ℕ) * Cy ^ 2) ≤ ε :=
    error_one_le hs.le hc₀ hF0 hK0le hgap0 hgap hτ1 hτB
  have hE2 : 2 * |m| * |((X j).T - t) * Real.log (4 * Real.pi * ((X j).T - t)) -
      s * Real.log (4 * Real.pi * s)| ≤ ε := by
    have hdist : dist ((X j).T - t) s < τh := by
      rw [Real.dist_eq, abs_of_nonneg hgap0]
      linarith
    have h := hh hdist
    simp only [Real.dist_eq] at h
    calc _ ≤ 2 * |m| * εh := mul_le_mul_of_nonneg_left h.le (by positivity)
      _ ≤ ε := hm2
  have hE3 : 4 * s * |pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - 1) (X j).T
      (X j).p - pointedNashEntropy (X j).S.base.metric (X j).K ((X j).T - r ^ 2) (X j).T
      (X j).p| ≤ ε := by
    calc _ ≤ 4 * s * (ε / (4 * s)) :=
          mul_le_mul_of_nonneg_left (hiN'.trans hεNs) (by positivity)
      _ = ε := by field_simp
  have hrad' : |(X j).toLimitRow.radial (y j) tp x - q z| ≤ ε := by
    have h := hiV' w hwV
    rwa [hwx] at h
  rw [erad] at hrad'
  refine le_of_le_of_eq ?_ epot.symm
  have := (abs_le.mp hrad').1
  linarith

end RicciFlow.Bamler.Structure
