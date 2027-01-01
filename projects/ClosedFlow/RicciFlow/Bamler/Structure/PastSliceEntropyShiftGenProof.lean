/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjectiveGenProof

/-! # The entropy floor at the past slice in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7116, using Bamler I,
arXiv:2008.07093, Corollary 5.11 (`pointedNashEntropy_comparison`) and Proposition 9.5
(`kernel_worldline_wasserstein_le`). This proves `PastSliceEntropyShiftStatementGen E n`
(`CentredPastFlatChartsInjectiveGenProof.lean`), the port of the `n = 4` proof
`pastSliceEntropyShift` (`PastSliceEntropyShiftProof.lean:74`).

Write `ρ = √(1/8)`, `r = T - ρ²` and `σ = (s + r)/2`. The `n = 4` argument is unchanged except
for its two dimensional constants:

* the comparison factor `√(n/(2(r - σ)) + n/(2(σ - s)))` is at most `√(n/49)` (both gaps exceed
  `49`), instead of `≤ 1`;
* the Ricci bound on `B_T(p, ρ) × [T - ρ², T]` is `|Ric| ≤ n² ρ⁻²` (`n² = 16` at `n = 4`), so
  the worldline estimate gives `W ≤ localKernelLocationConstant n 1 n² · ρ`.

Hence `C₀ = √(n/49) · localKernelLocationConstant n 1 n² · ρ`, depending on `n` only. As a
consequence, `centredPastFlatChartsInjectiveGen_of_decay` closes `A (4)` over the decay binder.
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
variable {n : ℕ}

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The comparison factor is at most `√(n/49)` once both reference gaps exceed `49`. -/
private theorem comparison_factor_le_gen {m a b : ℝ} (hm : 0 ≤ m) (ha : 49 ≤ a)
    (hb : 49 ≤ b) : Real.sqrt (m / (2 * a) - -m / (2 * b)) ≤ Real.sqrt (m / 49) := by
  apply Real.sqrt_le_sqrt
  have h1 : m / (2 * a) ≤ m / 98 :=
    div_le_div_of_nonneg_left hm (by norm_num) (by linarith)
  have h2 : m / (2 * b) ≤ m / 98 :=
    div_le_div_of_nonneg_left hm (by norm_num) (by linarith)
  rw [neg_div]
  linarith

/-- **`PastSliceEntropyShiftStatementGen`** (Bamler III TeX line 7116; Bamler I Corollary 5.11
and Proposition 9.5): the entropy floor at `(p, T)` moves to `(p, T - 1/8)` at the midpoint
reference time, with the loss `√(n/49) · localKernelLocationConstant n 1 n² · √(1/8)`. -/
theorem pastSliceEntropyShiftGen : PastSliceEntropyShiftStatementGen.{u} E n := by
  intro hdim hn2
  set ρ : ℝ := Real.sqrt (1 / 8) with hρdef
  refine ⟨Real.sqrt ((n : ℝ) / 49) *
    (Transport.localKernelLocationConstant n 1 ((n : ℝ) ^ 2) * ρ), ?_⟩
  intro X p s T A hks hsT hreg hTX hN hcurv
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hn : 0 < Module.finrank ℝ E := by omega
  have hnR : (Module.finrank ℝ E : ℝ) = n := by rw [hdim]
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
          (n : ℝ) ^ 2 / ρ ^ 2 := by
    intro t ht y hy
    have hRm := RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound
      X.data.S one_pos hcurv ⟨hρ0, hρ1⟩ (X.domain.regular_subset (hreg2 ht))
      ⟨ht.1, by linarith [ht.2, pow_pos hρ0 2]⟩ (y := y) (by rw [one_mul] at hy; exact hy)
    have hRc := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain t y
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at hRc
    rw [hnR] at hRc
    have hinv : ρ⁻¹ ^ 2 = 1 / ρ ^ 2 := by rw [inv_pow, one_div]
    calc Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y))
        ≤ (n : ℝ) ^ 2 * Real.sqrt (normSq0S (X.data.S.base.metric t) y 4
          (metricRm04At (X.data.S.base.metric t) y)) := hRc
      _ ≤ (n : ℝ) ^ 2 * ρ⁻¹ ^ 2 := by gcongr
      _ = (n : ℝ) ^ 2 / ρ ^ 2 := by rw [hinv]; ring
  have hW := Transport.kernel_worldline_wasserstein_le X.data.S X.data.isSolution hρ0 one_pos
    (by positivity) (hreg2.trans X.domain.regular_subset) (Ioo_subset_Icc_self.trans hreg2)
    hg2 p hRic X'.kernel hK2
  rw [hdim] at hW
  have hW' := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Transport.localKernelLocationConstant_pos n one_pos).le hρ0.le) hW
  -- assembly
  have hfac := comparison_factor_le_gen (Nat.cast_nonneg (Module.finrank ℝ E)) hgap1 hgap2
  rw [hnR] at hfac
  set W := (riemannianWassersteinOne (X.data.S.base.metric (T - ρ ^ 2))
      (conjugateKernelProbability X.data.S.base.metric X'.kernel hK2 le_rfl
        (by nlinarith [sq_nonneg ρ]) le_rfl p)
      (Measure.dirac p).toProbabilityMeasure).toReal with hWdef
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  change pointedNashEntropy X.data.S.family.metric X'.kernel σ T p -
      pointedNashEntropy X.data.S.family.metric X'.kernel σ r p ≤
    Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - σ)) -
      -(Module.finrank ℝ E : ℝ) / (2 * (σ - s))) * W at hcomp
  rw [hnR] at hcomp
  have hprod : Real.sqrt ((n : ℝ) / (2 * (r - σ)) - -(n : ℝ) / (2 * (σ - s))) * W ≤
      Real.sqrt ((n : ℝ) / 49) *
        (Transport.localKernelLocationConstant n 1 ((n : ℝ) ^ 2) * ρ) :=
    mul_le_mul hfac hW' hW0 (Real.sqrt_nonneg _)
  linarith

/-- **`CentredPastFlatChartsInjectiveStatementGen` over the decay binder alone**: the
entropy-shift child of `centredPastFlatChartsInjectiveGen_of_children` is
`pastSliceEntropyShiftGen`. -/
theorem centredPastFlatChartsInjectiveGen_of_decay
    (hdecay : CentredPastCurvatureDecayStatementGen.{u} E n) :
    CentredPastFlatChartsInjectiveStatementGen.{u} E n :=
  centredPastFlatChartsInjectiveGen_of_children hdecay pastSliceEntropyShiftGen

end RicciFlow.Bamler.Structure
