/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjOnChildren
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Bamler.Regularity.CurvatureRadiusNorm
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound

/-! # The entropy floor at the past slice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7116, using Bamler I,
arXiv:2008.07093, Corollary 5.11 (`pointedNashEntropy_comparison`) and Proposition 9.5
(`HKCenterConstantRmBound`, formalized as `kernel_worldline_wasserstein_le`). This proves
`PastSliceEntropyShiftStatement`.

Write `ρ = √(1/8)`, `r = T - ρ²` and `σ = (s + r)/2`. On the regular-slab kernel
`X.atRegularPole s T` (which agrees with the supplied kernel on `[s, T]`):

* monotonicity in the scale gives `𝒩_σ(p, T) ≥ 𝒩_s(p, T) ≥ -A`;
* the common-slice comparison at the reference `σ` and slice `r` gives
  `𝒩_σ(p, T) - 𝒩_σ(p, r) ≤ √(n/(2(r - σ)) + n/(2(σ - s))) · d_{W₁}^{r}(ν_{p,T;r}, δ_p)`,
  with the scalar bound `R(σ) ≥ -n/(2(σ - s))`; both gaps exceed `49`, so the factor is `≤ 1`;
* `r_Rm(p, T) ≥ 1` gives `|Rm| ≤ ρ⁻²`, hence `|Ric| ≤ n² ρ⁻²`, on `B_T(p, ρ) × [T - ρ², T]`,
  and the worldline estimate bounds `d_{W₁}^{r}(ν_{p,T;r}, δ_p)` by
  `C₀ = localKernelLocationConstant 4 1 16 · ρ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The comparison factor is at most one once both reference gaps exceed `49`. -/
private theorem comparison_factor_le_one {n a b : ℝ} (hn : n = 4) (ha : 49 ≤ a)
    (hb : 49 ≤ b) : Real.sqrt (n / (2 * a) - -n / (2 * b)) ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  subst hn
  have h1 : 4 / (2 * a) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : 4 / (2 * b) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [neg_div]
  linarith

/-- **`PastSliceEntropyShiftStatement`** (Bamler III TeX line 7116; Bamler I Corollary 5.11
and Proposition 9.5): the entropy floor at `(p, T)` moves to `(p, T - 1/8)` at the midpoint
reference time, with the universal loss `localKernelLocationConstant 4 1 16 · √(1/8)`. -/
theorem pastSliceEntropyShift : PastSliceEntropyShiftStatement.{u} E := by
  intro hdim
  set ρ : ℝ := Real.sqrt (1 / 8) with hρdef
  refine ⟨Transport.localKernelLocationConstant 4 1 16 * ρ, ?_⟩
  intro X p s T A hks hsT hreg hTX hN hcurv
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hn : 0 < Module.finrank ℝ E := by omega
  have hn4 : (Module.finrank ℝ E : ℝ) = 4 := by rw [hdim]; norm_num
  have hρsq : ρ ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by norm_num)
  have hρ1 : ρ < 1 := by
    rw [hρdef, Real.sqrt_lt' one_pos]
    norm_num
  rw [show T - 1 / 8 = T - ρ ^ 2 by rw [hρsq]]
  -- the regular slab `[s, T]` and its kernel
  have hst : s < T := by linarith
  have hreg' : Icc s T ⊆ X.domain.regular := fun t ht => hreg ⟨ht.1, by linarith [ht.2]⟩
  let X' := X.atRegularPole s T hst hreg'
  have hK : IsEvolvingHeatKernel X.data.S.family.metric s T X'.kernel := X'.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg'
  have hflow : Ioo s T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg'
  have hcar : Icc s T ⊆ X.domain.carrier := hreg'.trans X.domain.regular_subset
  -- the times
  set r : ℝ := T - ρ ^ 2 with hrdef
  set σ : ℝ := (s + r) / 2 with hσdef
  have hsσ : s < σ := by rw [hσdef, hrdef, hρsq]; linarith
  have hσr : σ < r := by rw [hσdef, hrdef, hρsq]; linarith
  have hrT : r ≤ T := by rw [hrdef, hρsq]; linarith
  have hgap1 : 49 ≤ r - σ := by rw [hσdef, hrdef, hρsq]; linarith
  have hgap2 : 49 ≤ σ - s := by rw [hσdef, hrdef, hρsq]; linarith
  -- transfer of the entropy hypothesis and the goal to the regular-slab kernel
  have hN' : -A ≤ pointedNashEntropy X.data.S.family.metric X'.kernel s T p := by
    have h := pointedNashEntropy_eq_of_kernel_row_eq (X.data.S.base.metric) fun y =>
      X.atRegularPole_kernel_eq s T hst hreg' hks (by linarith) le_rfl hst le_rfl p y
    exact h ▸ hN
  have hgoal : pointedNashEntropy X.data.S.family.metric X'.kernel σ r p =
      pointedNashEntropy X.data.S.base.metric X.kernel σ r p :=
    pointedNashEntropy_eq_of_kernel_row_eq (X.data.S.base.metric) fun y =>
      X.atRegularPole_kernel_eq s T hst hreg' hks (by linarith) hsσ.le hσr hrT p y
  rw [← hgoal]
  -- monotonicity in the scale
  have hm := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg le_rfl
    hflow hcar hn p
  have hmono := hm (show T - σ ∈ Ioc 0 (T - s) from ⟨by linarith, by linarith⟩)
    (show T - s ∈ Ioc 0 (T - s) from ⟨by linarith, le_rfl⟩) (by linarith)
  simp only [sub_sub_cancel] at hmono
  -- the scalar lower bound at the reference `σ`
  have hR (y : X.data.M) : -(Module.finrank ℝ E : ℝ) / (2 * (σ - s)) ≤
      metricScalarAt (X.data.S.family.metric σ) y :=
    scalar_curvature_ge_neg_dim_div_two_time_of_complete X.data.S X.data.isSolution hsσ
      (fun t ht => hcar ⟨ht.1, ht.2.trans (hσr.le.trans hrT)⟩)
      (fun t ht => hflow ⟨ht.1, ht.2.trans_le (hσr.le.trans hrT)⟩)
      (fun t _ => RiemannianMetricComplete.of_compact _) y
  -- the common-slice comparison
  have hcomp := pointedNashEntropy_comparison X.data.S X.data.isSolution hK hg hflow hcar
    hsσ.le hσr hrT le_rfl le_rfl hrT hn _ hR p p
  have hself : conjugateKernelProbability X.data.S.family.metric X'.kernel hK
      (hsσ.le.trans hσr.le) le_rfl hrT p = (Measure.dirac p).toProbabilityMeasure :=
    conjugateKernelProbability_self _ _ hK _ hrT p
  rw [hself] at hcomp
  simp only [div_self (sub_pos.mpr hσr).ne', Real.log_one, mul_zero, add_zero] at hcomp
  -- the worldline estimate on `[T - ρ², T]`
  have hsr : s ≤ r := (hsσ.trans hσr).le
  have hrlt : r < T := by rw [hrdef]; linarith [pow_pos hρ0 2]
  have hK2 : IsEvolvingHeatKernel X.data.S.base.metric (T - ρ ^ 2) T X'.kernel :=
    hK.restrict hg hsr hrlt le_rfl
  have hreg2 : Icc (T - ρ ^ 2) T ⊆ X.domain.regular :=
    fun t ht => hreg' ⟨hsr.trans ht.1, ht.2⟩
  have hg2 := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg2
  have hRic : ∀ t ∈ Icc (T - ρ ^ 2) T, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric T) p y < ENNReal.ofReal (1 * ρ) →
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y)) ≤
          16 / ρ ^ 2 := by
    intro t ht y hy
    have hRm := RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound
      X.data.S one_pos hcurv ⟨hρ0, hρ1⟩ (X.domain.regular_subset (hreg2 ht))
      ⟨ht.1, by linarith [ht.2, pow_pos hρ0 2]⟩ (y := y) (by rw [one_mul] at hy; exact hy)
    have hRc := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain t y
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at hRc
    have hfin : ((Module.finrank ℝ E : ℝ)) ^ 2 = 16 := by rw [hn4]; norm_num
    rw [hfin] at hRc
    have hinv : ρ⁻¹ ^ 2 = 1 / ρ ^ 2 := by rw [inv_pow, one_div]
    calc Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y))
        ≤ 16 * Real.sqrt (normSq0S (X.data.S.base.metric t) y 4
          (metricRm04At (X.data.S.base.metric t) y)) := hRc
      _ ≤ 16 * ρ⁻¹ ^ 2 := by gcongr
      _ = 16 / ρ ^ 2 := by rw [hinv]; ring
  have hW := Transport.kernel_worldline_wasserstein_le X.data.S X.data.isSolution hρ0 one_pos
    (by norm_num) (hreg2.trans X.domain.regular_subset) (Ioo_subset_Icc_self.trans hreg2)
    hg2 p hRic X'.kernel hK2
  rw [hdim] at hW
  have hW' := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Transport.localKernelLocationConstant_pos 4 one_pos).le hρ0.le) hW
  -- assembly
  have hfac := comparison_factor_le_one hn4 hgap1 hgap2
  set W := (riemannianWassersteinOne (X.data.S.base.metric (T - ρ ^ 2))
      (conjugateKernelProbability X.data.S.base.metric X'.kernel hK2 le_rfl
        (by nlinarith [sq_nonneg ρ]) le_rfl p)
      (Measure.dirac p).toProbabilityMeasure).toReal with hWdef
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  change pointedNashEntropy X.data.S.family.metric X'.kernel σ T p -
      pointedNashEntropy X.data.S.family.metric X'.kernel σ r p ≤
    Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - σ)) -
      -(Module.finrank ℝ E : ℝ) / (2 * (σ - s))) * W at hcomp
  have hprod : Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - σ)) -
      -(Module.finrank ℝ E : ℝ) / (2 * (σ - s))) * W ≤ W := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac hW0
  linarith

end RicciFlow.Bamler.Structure
