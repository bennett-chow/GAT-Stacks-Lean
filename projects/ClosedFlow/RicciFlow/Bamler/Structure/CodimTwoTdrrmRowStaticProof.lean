/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusProof
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # Propagation of staticity to the chart points, over the chart scalar child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (line 5818, "static at that scale").

`CodimTwoTdrrmRowStaticStatementGen E n` (`CodimTwoTdrrmRowRadiusProof.lean`) is closed here
(`codimTwoTdrrmRowStatic_of_chartScalar`) over one child:

* `CodimTwoTdrrmRowChartScalarStatementGen E n`: the scalar curvature of the rows at the chart
  points `x'ᵢ = ψᵢ(z)` and time `Tᵢ - a` tends to zero. (The metrics converge in `C²` at `z`
  by `SliceConvergence.metric_converges`, so the scalar curvatures converge to that of the
  slice metric of `ℛ_{-a}` at `z`, which vanishes since `ℛ` is Ricci flat below the top,
  `Thm_limit_from_strong_splitting`, lines 5896–5897; cf. `CodimTwoLimitRegularFlatGen`.)

Proved here: the pointwise scalar floor `R ≥ -n / (2 (t - t₀))` on the band, from the minimum
principle (`scalar_lower_bound_from_earlier_slice`) with `t₀ = Tᵢ - tolerance⁻¹ → -∞`, and the
staticity criterion `isScaleNormalizedAlmostStatic_of_pole_scalar` (the Ricci energy and the
scalar means are controlled by the scalar curvature at the base point and the floor). The
statement then holds with `β = 1`, indeed at every scale `ρ > 0`.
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

variable (E) in
/-- **Child (scalar curvature at the chart points tends to zero).** Along an `𝔽`-limit of bad
rows with tolerances tending to zero, for `a ∈ (1, 2)` and smooth convergence `L` of the rows
at times `Tᵢ - a` to the slice `ℛ_{-a}`, the row scalar curvature at the chart points
`ψᵢ(z)` and time `Tᵢ - a` tends to zero, for every `z`.

Why true. `L.metric_converges` gives `C²` convergence of the pulled back metrics in a chart
around `z`, so `R(ψᵢ(z), Tᵢ - a) → R_g(z)` for the slice metric `g` of `ℛ_{-a}`
(the dimension-generic jet lemmas of `ChartScalar`, as in `rowChartScalarConvergenceRowsGen`);
and `R_g = 0` since the regular part of the limit is Ricci flat below the top
(`Thm_limit_from_strong_splitting`, lines 5896–5897, `CodimTwoLimitRegularFlatGen`). -/
def CodimTwoTdrrmRowChartScalarStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      ∀ z, Tendsto (fun i => metricScalarAt
          ((X (φ (σ i))).S.base.metric ((X (φ (σ i))).T + -a)) (L.chart i z)) atTop (𝓝 0)

/-- **The scalar floor on late rows.** On a bad row whose slab start lies before
`s - ε⁻¹ ρ² - n ρ² / ε`, the scalar curvature on the band `[s - ε⁻¹ ρ², s]` is at least
`-ε ρ⁻²`. -/
theorem CodimTwoBadRowGen.scalar_floor_on_band {n : ℕ} {Y : ℝ}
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
slice time `s = T - a`. -/
theorem CodimTwoBadRowGen.eventually_splittingStart_add_le {n : ℕ} {Y : ℝ}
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

/-- **Propagation of staticity to the chart points, over the chart scalar child.** -/
theorem codimTwoTdrrmRowStatic_of_chartScalar {n : ℕ}
    (hscal : CodimTwoTdrrmRowChartScalarStatementGen.{u} E n) :
    CodimTwoTdrrmRowStaticStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    ε hε
  refine ⟨1, one_pos, fun z _ ρ hρ => ?_⟩
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hρ0 : 0 < ρ := hρ.1
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  have hconv := (hscal hdim Y X htol φ R C hRC a ha σ hσ L z).comp hχ.tendsto_atTop
  have hR_ev := hconv.eventually (gt_mem_nhds (div_pos hε.1 hρ2))
  filter_upwards [hR_ev, CodimTwoBadRowGen.eventually_splittingStart_add_le htol hψ a ε ρ
    ((Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε)] with i hRi hstart
  set Z := X (φ (σ (χ i))) with hZ
  have hsT : Z.T + -a ≤ Z.T := by linarith [ha.1]
  have hc0 : 0 ≤ (Module.finrank ℝ E : ℝ) * ρ ^ 2 / ε := by
    have := hε.1
    positivity
  have has : splittingStart Z.T Z.tolerance 1 ≤ splittingStart (Z.T + -a) ε ρ := by
    linarith
  have hcarrier : Icc (splittingStart (Z.T + -a) ε ρ) (Z.T + -a) ⊆ Z.D.carrier :=
    (Icc_subset_Icc has hsT).trans Z.toLimitRow.window
  have hflow : Ioo (splittingStart Z.T Z.tolerance 1) (Z.T + -a) ⊆ Z.D.regular :=
    fun w hw => Z.toLimitRow.regularSlab ⟨hw.1, hw.2.trans_le hsT⟩
  have hfloor := Z.scalar_floor_on_band hpos hε.1 hρ0 hsT hstart
  refine isScaleNormalizedAlmostStatic_of_pole_scalar Z.S Z.toLimitRow.isSolutionOn
    Z.toLimitRow.heatKernel Z.toLimitRow.locallySmooth hflow has hsT hcarrier hε hρ0
    (L.chart (χ i) z) ?_ ?_
  · intro t ht x
    have hle : splittingEnd (Z.T + -a) ε ρ ≤ Z.T + -a := by
      simp only [splittingEnd]
      have := hε.1
      have : 0 ≤ ε * ρ ^ 2 := by positivity
      linarith
    exact hfloor t ⟨ht.1, ht.2.trans hle⟩ x
  · have h := (lt_div_iff₀ hρ2).mp hRi
    have h' : metricScalarAt (Z.S.base.metric (Z.T + -a)) (L.chart (χ i) z) * ρ ^ 2 < ε := h
    linarith

end RicciFlow.Bamler.Structure
