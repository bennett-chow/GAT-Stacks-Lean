/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioScalar
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # The staticity child of RowRadiusRatio′, over the flatness of the regular part

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound` (line 5818).

`CodimTwoTdrrmRatioStaticStatementGen E n` (`CodimTwoTdrrmRowRadiusRatio.lean`) is proved here
(`codimTwoTdrrmRatioStatic_of_limitRegularFlat`) over the project statement
`CodimTwoLimitRegularFlatGen E n` (`Thm_limit_from_strong_splitting`, lines 5896–5897), with
`β = 1` at every scale `ρ > 0`: the row scalar curvature at the chart points tends to the
(vanishing) scalar curvature of `ℛ_{-s}`, the pointwise floor `R ≥ -ε ρ⁻²` comes from the
minimum principle on late rows, and `isScaleNormalizedAlmostStatic_of_pole_scalar` concludes.
The two row lemmas are ports (renamed) of those in `CodimTwoTdrrmRowStaticProof.lean`, which
is not imported (it imports the RowRadius tree).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The scalar floor on late rows.** On a bad row whose slab start lies before
`s - ε⁻¹ ρ² - n ρ² / ε`, the scalar curvature on the band `[s - ε⁻¹ ρ², s]` is at least
`-ε ρ⁻²`. -/
theorem CodimTwoBadRowGen.scalar_floor_on_band_ratio {n : ℕ} {Y : ℝ}
    (hpos : 0 < Module.finrank ℝ E) (Z : CodimTwoBadRowGen.{u} E n Y) {s ε ρ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hsT : s ≤ Z.T)
    (hstart : splittingStart Z.T Z.tolerance 1 + (Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε ≤
      splittingStart s ε ρ) :
    ∀ t ∈ Icc (splittingStart s ε ρ) s, ∀ x,
      -ε * ρ⁻¹ ^ 2 ≤ metricScalarAt (Z.S.base.metric t) x := by
  intro t ht x
  set t₀ := splittingStart Z.T Z.tolerance 1 with ht₀
  have hnR : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hpos
  have : NeZero (Module.finrank ℝ E) := ⟨hpos.ne'⟩
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hgap : (Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε ≤ t - t₀ := by linarith [ht.1]
  have hgap0 : 0 < (Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε := by positivity
  have ht₀t : t₀ < t := by linarith
  have htT : t ≤ Z.T := ht.2.trans hsT
  have hwin := Z.toLimitRow.window
  have hslab : Icc t₀ t ⊆ Z.D.carrier := (Icc_subset_Icc le_rfl htT).trans hwin
  have hreg : Ioo t₀ t ⊆ Z.D.regular :=
    fun w hw => Z.toLimitRow.regularSlab ⟨hw.1, hw.2.trans_le htT⟩
  have h := scalar_lower_bound_from_earlier_slice Z.S Z.toLimitRow.isSolutionOn ht₀t hslab
    hreg x
  have hS : Z.S.scalar t x = metricScalarAt (Z.S.base.metric t) x := rfl
  rw [hS] at h
  have hkey : (Module.finrank ℝ E : ℝ) / (2 * (t - t₀)) ≤ ε * ρ⁻¹ ^ 2 := by
    rw [div_le_iff₀ (by linarith), inv_pow]
    have h1 : (Module.finrank ℝ E : ℝ) = ε * (ρ ^ 2)⁻¹ * ((Module.finrank ℝ E : ℝ) *
        ρ ^ 2 / ε) := by
      field_simp
    have h2 : ε * (ρ ^ 2)⁻¹ * ((Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε) ≤
        ε * (ρ ^ 2)⁻¹ * (t - t₀) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    nlinarith [h1, h2, show 0 ≤ ε * (ρ ^ 2)⁻¹ * (t - t₀) by
      have : 0 ≤ t - t₀ := by linarith
      positivity]
  have hneg : -(Module.finrank ℝ E : ℝ) / (2 * (t - t₀)) =
      -((Module.finrank ℝ E : ℝ) / (2 * (t - t₀))) := neg_div _ _
  linarith

/-- On late rows of a subsequence, the slab start lies before `s - ε⁻¹ ρ² - n ρ² / ε` at the
slice time `T - a`. -/
theorem CodimTwoBadRowGen.eventually_splittingStart_add_le_ratio {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (a ε r c : ℝ) :
    ∀ᶠ i in atTop, splittingStart (X (ψ i)).T (X (ψ i)).tolerance 1 + c ≤
      splittingStart ((X (ψ i)).T + -a) ε r := by
  have hpos : ∀ i, 0 < (X i).tolerance := fun i => (X i).tolerance_mem.1
  have hw : Tendsto (fun i => (X i).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htol, Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun i => ((X (ψ i)).tolerance)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hw).comp hψ
  filter_upwards [hinv.eventually_ge_atTop (a + ε⁻¹ * r ^ 2 + c)] with i hi
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- **The staticity child of RowRadiusRatio′, over the flatness of the regular part.** -/
theorem codimTwoTdrrmRatioStatic_of_limitRegularFlat {n : ℕ}
    (hF : CodimTwoLimitRegularFlatGen.{u} E n) :
    CodimTwoTdrrmRatioStaticStatementGen.{u} E n := by
  intro _ hdim Y ε hε
  refine ⟨1, one_pos, ?_⟩
  intro X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z _ ρ hρ
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hρ0 : 0 < ρ := hρ.1
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  have hscal := L.tendsto_metricScalarAt_ratio hdim.symm z
  rw [ratioSliceScalarFlat_of_limitRegularFlat hF hdim X htol φ R C hRC hs z] at hscal
  have hconv := hscal.comp hχ.tendsto_atTop
  have hR_ev := hconv.eventually (gt_mem_nhds (div_pos hε.1 hρ2))
  filter_upwards [hR_ev, CodimTwoBadRowGen.eventually_splittingStart_add_le_ratio htol hψ s ε ρ
    ((Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε)] with i hRi hstart
  set Z := X (φ (σ (χ i))) with hZ
  have hsT : Z.T + -s ≤ Z.T := by linarith
  have hc0 : 0 ≤ (Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε := by
    have := hε.1
    positivity
  have has : splittingStart Z.T Z.tolerance 1 ≤ splittingStart (Z.T + -s) ε ρ := by
    linarith
  have hcarrier : Icc (splittingStart (Z.T + -s) ε ρ) (Z.T + -s) ⊆ Z.D.carrier :=
    (Icc_subset_Icc has hsT).trans Z.toLimitRow.window
  have hflow : Ioo (splittingStart Z.T Z.tolerance 1) (Z.T + -s) ⊆ Z.D.regular :=
    fun w hw => Z.toLimitRow.regularSlab ⟨hw.1, hw.2.trans_le hsT⟩
  have hfloor := Z.scalar_floor_on_band_ratio hpos hε.1 hρ0 hsT hstart
  refine isScaleNormalizedAlmostStatic_of_pole_scalar Z.S Z.toLimitRow.isSolutionOn
    Z.toLimitRow.heatKernel Z.toLimitRow.locallySmooth hflow has hsT hcarrier hε hρ0
    (L.chart (χ i) z) ?_ ?_
  · intro t ht x
    have hle : splittingEnd (Z.T + -s) ε ρ ≤ Z.T + -s := by
      simp only [splittingEnd]
      have := hε.1
      have : 0 ≤ ε * ρ ^ 2 := by positivity
      linarith
    exact hfloor t ⟨ht.1, ht.2.trans hle⟩ x
  · have h := (lt_div_iff₀ hρ2).mp hRi
    have h' : metricScalarAt (Z.S.base.metric (Z.T + -s)) (L.chart (χ i) z) * ρ ^ 2 < ε := h
    linarith

end RicciFlow.Bamler.Structure
