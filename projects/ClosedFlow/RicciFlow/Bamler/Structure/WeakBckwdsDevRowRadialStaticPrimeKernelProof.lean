/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialStaticPrimeChildren
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled

/-! # Child (K): the conjugate-kernel comparison over a full gap range

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_inheriting_bounds` (l.2586) at
`α₁ = 0`. `sourceGapWeightedComparison` proves `SourceGapWeightedComparisonStatement`
(`WeakBckwdsDevRowRadialStaticPrimeChildren.lean`) from the arbitrary-scale weighted
comparison `weighted_kernel_measure_comparison_bound`.

The intermediate time is `r' = t₁ - q (t₁ - s)` with `q = L₁/(1 + L₁)`, where `L₁ = 1/(c + 1)`
meets the smallness condition `c L₁ ≤ 1` of the comparison. Then `t₁ - r' = L₁ (r' - s)`,
`r' - s = (t₁ - s)/(1 + L₁) ≥ λ/(1 + L₁)`, so that `T - r' ≤ L₀ (r' - s)` with
`L₀ = (4 + Λ)(1 + L₁)/λ`, the transport bound `B` is `≤ D √(r' - s)` with
`D = max(B, 0) √((1 + L₁)/λ)`, and `R(s) ≥ -1 ≥ -Λ/(r' - s)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (K) is proved**, from `weighted_kernel_measure_comparison_bound`. -/
theorem sourceGapWeightedComparison : SourceGapWeightedComparisonStatement.{u} E := by
  intro _ Y B lam Lam α hlam hLam hα
  set Rc : ℝ := -Lam with hRc
  set c : ℝ := 32 * (((1 - α) / (1 - 0)) / (1 - (1 - α) / (1 - 0))) *
    (kernelProfileLipschitz (Module.finrank ℝ E) 1 Rc : ℝ) ^ 2 with hc_def
  have hc : 0 ≤ c := by
    have h1 : 0 ≤ ((1 - α) / (1 - 0)) / (1 - (1 - α) / (1 - 0)) := by
      rw [sub_zero, div_one]
      exact div_nonneg (by linarith [hα.2]) (by linarith [hα.1])
    rw [hc_def]
    positivity
  set L1 : ℝ≥0 := ⟨1 / (c + 1), by positivity⟩ with hL1_def
  have hL1r : (L1 : ℝ) = 1 / (c + 1) := rfl
  have hL1pos : 0 < (L1 : ℝ) := by rw [hL1r]; positivity
  have hsmall : c * (L1 : ℝ) ≤ 1 := by
    rw [hL1r, mul_one_div, div_le_one (by linarith)]
    linarith
  have hLampos : 0 < Lam := hlam.trans_le hLam
  set L0 : ℝ≥0 := ⟨(4 + Lam) * (1 + (L1 : ℝ)) / lam, by positivity⟩ with hL0_def
  have hL0r : (L0 : ℝ) = (4 + Lam) * (1 + (L1 : ℝ)) / lam := rfl
  set D : ℝ≥0 := ⟨max B 0 * Real.sqrt ((1 + (L1 : ℝ)) / lam), by positivity⟩ with hD_def
  have hDr : (D : ℝ) = max B 0 * Real.sqrt ((1 + (L1 : ℝ)) / lam) := rfl
  set C₀ := weightedKernelComparisonConstant (Module.finrank ℝ E) α 0 Rc Y D L0 L1 with hC₀
  refine ⟨max C₀ 1, lt_max_of_lt_right one_pos, ?_⟩
  intro X x t₁ hJ hks ht₁T hTt₁ hR hN hW s hs
  have hts1 : lam ≤ t₁ - s := by linarith [hs.2]
  have hts2 : t₁ - s ≤ Lam := by linarith [hs.1]
  have h1L : 0 < 1 + (L1 : ℝ) := by linarith
  set q : ℝ := (L1 : ℝ) / (1 + (L1 : ℝ)) with hq_def
  set r' : ℝ := t₁ - q * (t₁ - s) with hr'_def
  have hr's : r' - s = (t₁ - s) / (1 + (L1 : ℝ)) := by
    rw [hr'_def, hq_def]
    field_simp
    ring
  have ht₁r' : t₁ - r' = (L1 : ℝ) * (r' - s) := by
    rw [hr's, hr'_def, hq_def]
    field_simp
    ring
  have hpos : 0 < r' - s := by rw [hr's]; exact div_pos (by linarith) h1L
  have hlow : lam / (1 + (L1 : ℝ)) ≤ r' - s := by
    rw [hr's]
    exact div_le_div_of_nonneg_right hts1 h1L.le
  have hrt₁ : r' ≤ t₁ := by nlinarith [ht₁r', hpos, hL1pos]
  have hrs1 : r' - s ≤ t₁ - s := by linarith
  have hsr : s < r' := by linarith
  have hK := X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have has : X.kernelStart ≤ s := by linarith [hs.1]
  -- the scalar floor at `s`
  have hRr : ∀ z, Rc / (r' - s) ≤ metricScalarAt (X.data.S.base.metric s) z := by
    intro z
    have h1 : Rc / (r' - s) ≤ -1 := by
      rw [div_le_iff₀ hpos, hRc]
      linarith
    exact h1.trans (hR s hs z)
  -- the time ratios
  have hL0 : X.time - r' ≤ (L0 : ℝ) * (r' - s) := by
    rw [hL0r]
    have h1 : X.time - r' ≤ 4 + Lam := by linarith
    have h2 : (4 + Lam) * (1 + (L1 : ℝ)) / lam * (lam / (1 + (L1 : ℝ))) = 4 + Lam := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left hlow
      (by positivity : (0 : ℝ) ≤ (4 + Lam) * (1 + (L1 : ℝ)) / lam)
    linarith
  have hL1 : t₁ - r' ≤ (L1 : ℝ) * (r' - s) := ht₁r'.le
  -- the transport bound at `r'`
  have hWr := hW r' (has.trans hsr.le) hrt₁
  have hDsq : max B 0 ≤ (D : ℝ) * Real.sqrt (r' - s) := by
    rw [hDr, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have h1 : 1 ≤ (1 + (L1 : ℝ)) / lam * (r' - s) := by
      have h2 := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ (1 + (L1 : ℝ)) / lam)
      have h3 : (1 + (L1 : ℝ)) / lam * (lam / (1 + (L1 : ℝ))) = 1 := by field_simp
      linarith
    have h4 : 1 ≤ Real.sqrt ((1 + (L1 : ℝ)) / lam * (r' - s)) := by
      exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt h1)
    nlinarith [le_max_right B 0]
  have hcomp := weighted_kernel_measure_comparison_bound (α₀ := α) (α₁ := 0) hα.1 hα.2 Rc Y
    D L0 L1 (by rw [← hc_def]; exact hsmall) X.data.S X.data.isSolution hK hg hflow hcarrier
    has hsr (hrt₁.trans ht₁T) hrt₁ le_rfl ht₁T X.data.basepoint x hRr hL0 hL1
    ((hWr.trans (le_max_left B 0)).trans hDsq) (Or.inl (hN s hs))
  have h1 : (conjugateKernelMeasure X.data.S.base.metric X.kernel t₁ x s).withDensity
      (fun z => ENNReal.ofReal (Real.exp (0 *
        kernelPotential X.data.S.base.metric X.kernel s t₁ x z))) =
      conjugateKernelMeasure X.data.S.base.metric X.kernel t₁ x s := by
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one]
    exact withDensity_one
  rw [← h1]
  refine hcomp.trans ?_
  intro A
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by simp)

end RicciFlow.Bamler.Structure
