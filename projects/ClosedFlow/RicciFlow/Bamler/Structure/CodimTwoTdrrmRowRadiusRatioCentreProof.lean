/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioKernelCentre
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioCentreSpeed

/-! # Centre proximity for RowRadiusRatio′

`codimTwoTdrrmRatioCentreProximity` proves the frozen
`CodimTwoTdrrmRatioCentreProximityStatementGen` (`CodimTwoTdrrmRowRadiusRatioKernelCentre.lean`)
with no children. Bamler II (Inventiones 2023), Lemma 9.19(a), in the smooth row form
`LimitRow.exists_edist_center_le` (`CodimTwoTdrrmRowRadiusRatioCentreSpeed.lean`):

* the slice convergence `L` gives a uniform curvature-radius floor `r₀` at the chart points
  `x'ᵢ = L.chart (χ i) z` at the time `t' = Tᵢ - s` (`SliceConvergence.radius_lower` on `{z}`);
* with `r = r₀/2`, `a = C + √H_n` and `τ₁ = min(r²/2, ρ²/(8a²))`, for `τ ≤ τ₁` and
  `t ∈ [t' - 2τ, t' - τ]` an `H_n`-centre `w` of `ν_{x'ᵢ, t'; t}` exists
  (`IsEvolvingHeatKernel.exists_isHnCenter`) and
  `d_t(x'ᵢ, w) ≤ a √(2τ) ≤ ρ/2 < ρ`, on rows late enough that the row starts lie below
  `t' - 2τ - 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every short backward kernel on a limit row has an `H_n`-centre (open slab times). -/
theorem LimitRow.exists_isHnCenter_of_start_lt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (x : Z.M) {t t' : ℝ} (hst : splittingStart Z.T Z.tolerance 1 < t)
    (htt' : t ≤ t') (ht'T : t' ≤ Z.T) : ∃ w, IsHnCenter Z.S.base.metric Z.K x t' t w := by
  have : PreconnectedSpace Z.M := Z.heatKernel.preconnectedSpace Z.start_lt
  have hSR : ∀ q ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T, ∀ (y : Z.M)
      (v : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (Z.S.base.metric q) y v v ≤
        deriv (fun q' => (Z.S.base.metric q').inner y v v) q := by
    intro q hq y v
    have hh := (metricDerivAt Z.S Z.isSolutionOn ⟨q, Z.regularSlab hq⟩ y v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  exact Z.heatKernel.exists_isHnCenter Z.locallySmooth hSR hst.le htt' ht'T x

/-- **Centre proximity, proved.** -/
theorem codimTwoTdrrmRatioCentreProximity {n : ℕ} :
    CodimTwoTdrrmRatioCentreProximityStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq
    z ρ hρ
  obtain ⟨Cc, hCc, hcen⟩ := LimitRow.exists_edist_center_le.{u} (E := E)
  obtain ⟨r₀, hr₀, hev⟩ := L.radius_lower {z} isCompact_singleton
  have hr : 0 < r₀ / 2 := half_pos hr₀
  have hH := Hn_pos (Module.finrank ℝ E)
  set H := Hn (Module.finrank ℝ E) with hHdef
  set a := Cc + Real.sqrt H with ha
  have hapos : 0 < a := by positivity
  refine ⟨min ((r₀ / 2) ^ 2 / 2) (ρ ^ 2 / (8 * a ^ 2)), lt_min (by positivity) (by positivity),
    fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hτr : τ ≤ (r₀ / 2) ^ 2 / 2 := hτ.2.trans (min_le_left _ _)
  have hτρ : τ ≤ ρ ^ 2 / (8 * a ^ 2) := hτ.2.trans (min_le_right _ _)
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [hχ.tendsto_atTop.eventually hev,
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 2 * τ + 1)]
    with i hri hstart t ht
  set Z := X (φ (σ (χ i))) with hZ
  have hrad : ENNReal.ofReal (r₀ / 2) <
      curvatureRadius Z.toLimitRow.S (L.chart (χ i) z) (Z.toLimitRow.T + -s) :=
    ((ENNReal.ofReal_lt_ofReal_iff hr₀).2 (half_lt_self hr₀)).trans_le (hri z rfl)
  have h1 : splittingStart Z.T Z.tolerance 1 < t := by linarith [ht.1]
  have h2 : t ≤ Z.T + -s := by linarith [ht.2]
  have h3 : Z.T + -s < Z.T := by linarith
  have hg2 : Z.T + -s - t ≤ 2 * τ := by linarith [ht.1]
  have hgap : Z.T + -s - t ≤ (r₀ / 2) ^ 2 := by linarith
  obtain ⟨w, hw⟩ := Z.toLimitRow.exists_isHnCenter_of_start_lt (L.chart (χ i) z) h1 h2 h3.le
  refine ⟨w, hw, ?_⟩
  have hd := hcen Z.toLimitRow (L.chart (χ i) z) hr h1 h2 h3 hgap hrad w hw
  have hsq : Real.sqrt (Z.T + -s - t) ≤ ρ / (2 * a) := by
    have h4 : Z.T + -s - t ≤ (ρ / (2 * a)) ^ 2 := by
      have e : (ρ / (2 * a)) ^ 2 = ρ ^ 2 / (8 * a ^ 2) * 2 := by
        field_simp
        ring
      rw [e]
      linarith
    calc Real.sqrt (Z.T + -s - t) ≤ Real.sqrt ((ρ / (2 * a)) ^ 2) := Real.sqrt_le_sqrt h4
      _ = ρ / (2 * a) := Real.sqrt_sq (by positivity)
  have hsplit : Real.sqrt (H * (Z.T + -s - t)) = Real.sqrt H * Real.sqrt (Z.T + -s - t) :=
    Real.sqrt_mul hH.le _
  have hlin : Cc * Real.sqrt (Z.T + -s - t) + Real.sqrt (H * (Z.T + -s - t)) =
      a * Real.sqrt (Z.T + -s - t) := by
    rw [hsplit, ha]
    ring
  have hmul : a * Real.sqrt (Z.T + -s - t) ≤ a * (ρ / (2 * a)) :=
    mul_le_mul_of_nonneg_left hsq hapos.le
  have e2 : a * (ρ / (2 * a)) = ρ / 2 := by
    field_simp
  refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).2 ?_)
  rw [hlin]
  linarith

end RicciFlow.Bamler.Structure
