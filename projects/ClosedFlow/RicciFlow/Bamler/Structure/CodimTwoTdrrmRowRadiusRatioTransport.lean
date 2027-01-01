/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioExtension
import RicciFlow.Bamler.Structure.LimitRowRegularScaleTransportProof

/-! # The transport child of RowRadiusRatio′ (`Lem_nu_Pstar_bound` at the slice time `-s`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(line 5810, `Lem_nu_Pstar_bound`); Bamler I, arXiv:2008.07093v3, `Thm_HK_pointwise_Gaussian`.

`codimTwoTdrrmRatioTransport` proves `CodimTwoTdrrmRatioTransportStatementGen E n`
(`CodimTwoTdrrmRowRadiusRatioExtension.lean`) by the Gaussian argument of
`limitRowRegularScaleTransport'` (`LimitRowRegularScaleTransportProof.lean`):

* the slice convergence gives a lower bound `K(xᵢ, Tᵢ; x'ᵢ, Tᵢ - s) ≥ c₀ > 0` at the chart points
  (`SliceConvergence.density_lower` on `{z}`);
* the Gaussian upper bound at an `H_n`-centre `cᵢ` of `ν_{xᵢ,Tᵢ; Tᵢ - s}`
  (`LimitRow.kernel_le_gaussian_at_center'`) and the pole entropy floor
  `𝒩_{xᵢ,Tᵢ}(s) ≥ -Y - (n/2) log(1 + 4s)` (`LimitRow.pointedNash_ge_of_scale`) bound
  `d(cᵢ, x'ᵢ)² ≤ 9 s B`;
* `d_{W₁}(ν, δ_{x'ᵢ}) ≤ d_{W₁}(ν, δ_{cᵢ}) + d(cᵢ, x'ᵢ) ≤ √(H_n s) + √(9 s B)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The transport child of RowRadiusRatio′, proved.** -/
theorem codimTwoTdrrmRatioTransport {n : ℕ} :
    CodimTwoTdrrmRatioTransportStatementGen.{u} E n := by
  intro _ hdim Y X htol φ R C hRC s hs σ hσ L hpt z
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  obtain ⟨η, hη, c₀, hc₀, hlow⟩ := L.density_lower {z} isCompact_singleton
  set G : ℝ := gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1
    with hG_def
  have hGpos : 0 < G := gaussianKernelBound_pos hn _ _
  set B : ℝ := max 0 (Real.log G - (Module.finrank ℝ E : ℝ) / 2 * Real.log s + Y +
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 4 * s) - Real.log c₀) with hB_def
  have hB0 : 0 ≤ B := le_max_left _ _
  refine ⟨Real.sqrt (Hn (Module.finrank ℝ E) * s) + Real.sqrt (9 * s * B), ?_⟩
  have hψ : Tendsto (fun i => φ (σ i)) atTop atTop := (hRC.1.comp hσ).tendsto_atTop
  have hpos : ∀ i, 0 < (X i).tolerance := fun i => (X i).tolerance_mem.1
  have hw : Tendsto (fun i => (X i).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htol, Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun i => ((X (φ (σ i))).tolerance)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hw).comp hψ
  filter_upwards [hlow, hinv.eventually_ge_atTop (2 * s)] with i hli hinvi h₁ h₂
  set Z := (X (φ (σ i))).toLimitRow with hZ
  have hK₀low : c₀ ≤ Z.K Z.p Z.T (L.chart i z) (Z.T + -s) := by
    have h := hli 0 ⟨by linarith, hη.le⟩ z (mem_singleton z)
    simpa only [add_zero] using h
  have hstart : Z.shiftStart ≤ -2 * s := by
    change splittingStart 0 (X (φ (σ i))).tolerance 1 ≤ -2 * s
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hstart' : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -s := h₁
  obtain ⟨c, hc⟩ := Z.heatKernel.exists_isHnCenter Z.locallySmooth Z.slab_superRicci'
    hstart' (by linarith : Z.T + -s ≤ Z.T + 0) (by linarith : Z.T + 0 ≤ Z.T) Z.p
  have hc1 : IsHnCenter Z.S.base.metric Z.K Z.p Z.T (Z.T + -s) c := by
    rw [add_zero] at hc
    exact hc
  -- the Gaussian bound at the centre
  have hG := Z.kernel_le_gaussian_at_center' (s := -s) (t := 0)
    (by have := Z.shiftStart_lt; linarith) (by linarith) le_rfl Z.p c (L.chart i z) hc
  rw [add_zero, zero_sub, neg_neg] at hG
  set d : ℝ := (riemannianEDistOf (Z.S.base.metric (Z.T + -s)) c (L.chart i z)).toReal
    with hd_def
  set N : ℝ := pointedNashEntropy Z.S.base.metric Z.K (Z.T + -s) Z.T Z.p with hN_def
  have hNl : -Y - (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 4 * s) ≤ N := by
    have := Z.pointedNash_ge_of_scale (a := s) hs (by linarith) hstart
    rw [sub_eq_add_neg Z.T s] at this
    exact this
  have hP0 : 0 < G * s ^ (-((Module.finrank ℝ E : ℝ) / 2)) * Real.exp (-N) := by positivity
  have hlog := Real.log_le_log hc₀ (hK₀low.trans hG)
  rw [Real.log_mul hP0.ne' (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hGpos.ne' (by positivity), Real.log_rpow hs, Real.log_exp,
    Real.log_exp] at hlog
  have hq : d ^ 2 / (9 * s) ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    linarith
  have hd2 : d ^ 2 ≤ 9 * s * B := by
    rw [div_le_iff₀ (by positivity)] at hq
    linarith
  have hd : d ≤ Real.sqrt (9 * s * B) := by
    have := Real.abs_le_sqrt hd2
    rwa [abs_of_nonneg ENNReal.toReal_nonneg] at this
  -- the transport triangle through `δ_c`
  set g := Z.S.base.metric (Z.T + -s) with hg
  have htri := riemannianWassersteinOne_toReal_triangle g
    (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ le_rfl Z.p)
    (Measure.dirac c).toProbabilityMeasure
    (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ le_rfl h₂ (L.chart i z))
  have hself : conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ le_rfl h₂
      (L.chart i z) = (Measure.dirac (L.chart i z)).toProbabilityMeasure :=
    conjugateKernelProbability_self _ _ _ _ _ _
  have hdd : riemannianWassersteinOne g (Measure.dirac c).toProbabilityMeasure
      (Measure.dirac (L.chart i z)).toProbabilityMeasure = riemannianEDistOf g c (L.chart i z) :=
    riemannianWassersteinOne_dirac_dirac _ _ _
  have hdd' : riemannianWassersteinOne g (Measure.dirac c).toProbabilityMeasure
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ le_rfl h₂ (L.chart i z)) =
      riemannianEDistOf g c (L.chart i z) := by
    rw [hself]
    exact hdd
  rw [hdd'] at htri
  have hTT : Z.T = (X (φ (σ i))).T := rfl
  have hcen : (riemannianWassersteinOne g (Measure.dirac c).toProbabilityMeasure
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ le_rfl Z.p)).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * s) := by
    refine (hc1.wassersteinOne_dirac_le Z.heatKernel h₁ le_rfl).trans (le_of_eq ?_)
    rw [hTT]
    congr 2
    ring
  have hcomm : riemannianWassersteinOne g
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ le_rfl Z.p)
      (Measure.dirac c).toProbabilityMeasure =
      riemannianWassersteinOne g (Measure.dirac c).toProbabilityMeasure
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ le_rfl Z.p) :=
    riemannianWassersteinOne_comm _ _ _
  rw [hcomm] at htri
  exact htri.trans (add_le_add hcen hd)

end RicciFlow.Bamler.Structure
