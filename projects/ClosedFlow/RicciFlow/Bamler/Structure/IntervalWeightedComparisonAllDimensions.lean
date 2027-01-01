/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalPrintedWeightedComparison
import RicciFlow.Bamler.Structure.IntervalSharpWeightedComparison
import RicciFlow.Bamler.Structure.ZeroDimensionTwoPole
import RicciFlow.Bamler.Structure.ZeroDimensionComparisonCoefficient

/-! # Original weighted kernel comparison in every dimension

The positive-dimensional branch reuses the original interval theorems.
In dimension zero, actual weighted Dirac identities and the original numerical
coefficient bounds give the same conclusions. Both strict kernel ages, both
zero comparison-age faces, and the printed second alternative's admission
are retained. The sharp exponent has the corrected negative sign.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The common-reference original interval comparison in every natural dimension. -/
theorem weighted_kernel_measure_comparison_bound_on_interval_all_dimensions
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (A : ℝ≥0) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s r t₀ t₁ : ℝ} (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (hslab : Icc s (max t₀ t₁) ⊆ J.carrier) (x₀ x₁ : M)
    (hR : ∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.base.metric s) y)
    (hL0 : t₀ - r ≤ (D : ℝ) ^ 2 * (r - s))
    (hL1 : t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
      (α₀ - α₁) / (1 - α₀) * (r - s)) :
    let hKslab := hK s (max t₀ t₁) (hsr.trans_le (ht₀.trans (le_max_left _ _))) hslab
    letI : PreconnectedSpace M :=
      hKslab.preconnectedSpace (hsr.trans_le (ht₀.trans (le_max_left _ _)))
    (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₀ (le_max_left _ _) x₀)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₁ (le_max_right _ _) x₁)).toReal
        ≤ D * Real.sqrt (r - s) →
    (-Y ≤ pointedNashEntropy S.base.metric K s t₀ x₀ ∨
      -Y ≤ pointedNashEntropy S.base.metric K s t₁ x₁) →
    (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
        (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.base.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (structureComparisonConstant (Module.finrank ℝ E) A Y D α₀ α₁) •
        (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
          (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.base.metric K s t₀ x₀ y)))
    := by
  classical
  by_cases hn : Module.finrank ℝ E = 0
  · dsimp only
    intro hW hN
    have hab := hsr.trans_le (ht₀.trans (le_max_left t₀ t₁))
    have hKs := hK s (max t₀ t₁) hab hslab
    have hY : 0 ≤ Y := by
      rcases hN with hN | hN
      · rw [pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hKs le_rfl
          (hsr.trans_le ht₀) (le_max_left _ _) x₀] at hN
        linarith only [hN]
      · rw [pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hKs le_rfl
          (hsr.trans_le ht₁) (le_max_right _ _) x₁] at hN
        linarith only [hN]
    rw [weightedKernelMeasures_eq_of_finrank_eq_zero (α₀ := α₀) (α₁ := α₁) hn hKs le_rfl
      (hsr.trans_le ht₀) (le_max_left _ _) (hsr.trans_le ht₁) (le_max_right _ _) x₀ x₁]
    intro B
    rw [Measure.smul_apply, smul_eq_mul]
    apply le_mul_of_one_le_left'
    simpa only [hn, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (one_le_structureComparisonConstant_zero A Y D α₀ α₁ hα hα₀ hY D.2)
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact weighted_kernel_measure_comparison_bound_on_interval hα hα₀ A Y D S
      hinterval hregular hflow hK hsr ht₀ ht₁ hslab x₀ x₁ hR hL0 hL1

/-- The printed entropy alternative in every dimension, with its original admission guard. -/
theorem weighted_kernel_measure_comparison_bound_printed_entropy_on_interval_all_dimensions
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (A : ℝ≥0) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s r t₀ t₁ : ℝ} (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (hslab : Icc s (max t₀ t₁) ⊆ J.carrier) (x₀ x₁ : M)
    (hR : ∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.base.metric s) y)
    (hL0 : t₀ - r ≤ (D : ℝ) ^ 2 * (r - s))
    (hL1 : t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
      (α₀ - α₁) / (1 - α₀) * (r - s)) :
    let hKslab := hK s (max t₀ t₁) (hsr.trans_le (ht₀.trans (le_max_left _ _))) hslab
    letI : PreconnectedSpace M :=
      hKslab.preconnectedSpace (hsr.trans_le (ht₀.trans (le_max_left _ _)))
    (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₀ (le_max_left _ _) x₀)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₁ (le_max_right _ _) x₁)).toReal
        ≤ D * Real.sqrt (r - s) →
    (-Y ≤ pointedNashEntropy S.base.metric K s t₀ x₀ ∨
      (t₁ - (t₀ - s) ∈ J.carrier ∧
        -Y ≤ pointedNashEntropy S.base.metric K (t₁ - (t₀ - s)) t₁ x₁)) →
    (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
        (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.base.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (structureComparisonPrintedConstant (Module.finrank ℝ E) A Y D α₀ α₁) •
        (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
          (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.base.metric K s t₀ x₀ y)))
    := by
  classical
  by_cases hn : Module.finrank ℝ E = 0
  · dsimp only
    intro hW hN
    have hab := hsr.trans_le (ht₀.trans (le_max_left t₀ t₁))
    have hKs := hK s (max t₀ t₁) hab hslab
    have hY : 0 ≤ Y := by
      rcases hN with hN | ⟨hscale, hN⟩
      · rw [pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hKs le_rfl
          (hsr.trans_le ht₀) (le_max_left _ _) x₀] at hN
        linarith only [hN]
      · have ht₁J : t₁ ∈ J.carrier := hslab ⟨(hsr.trans_le ht₁).le, le_max_right _ _⟩
        have hpair : t₁ - (t₀ - s) < t₁ := sub_lt_self _ (sub_pos.mpr (hsr.trans_le ht₀))
        have hKe := hK (t₁ - (t₀ - s)) t₁ hpair (hinterval.out hscale ht₁J)
        rw [pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hKe le_rfl hpair
          le_rfl x₁] at hN
        linarith only [hN]
    rw [weightedKernelMeasures_eq_of_finrank_eq_zero (α₀ := α₀) (α₁ := α₁) hn hKs le_rfl
      (hsr.trans_le ht₀) (le_max_left _ _) (hsr.trans_le ht₁) (le_max_right _ _) x₀ x₁]
    intro B
    rw [Measure.smul_apply, smul_eq_mul]
    apply le_mul_of_one_le_left'
    simpa only [hn, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (one_le_structureComparisonPrintedConstant_zero A Y D α₀ α₁ hα hα₀ hY D.2)
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact weighted_kernel_measure_comparison_bound_printed_entropy_on_interval hα hα₀ A Y D S
      hinterval hregular hflow hK hsr ht₀ ht₁ hslab x₀ x₁ hR hL0 hL1

/-- The sharp original interval comparison in every dimension,
with the negative entropy exponent. -/
theorem weighted_kernel_measure_comparison_sharp_bound_on_interval_all_dimensions
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (A D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s r t₀ t₁ : ℝ} (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (hslab : Icc s (max t₀ t₁) ⊆ J.carrier) (x₀ x₁ : M)
    (hR : ∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.base.metric s) y)
    (hL0 : t₀ - r ≤ (D : ℝ) ^ 2 * (r - s))
    (hL1 : t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
      (α₀ - α₁) / (1 - α₀) * (r - s)) :
    let hKslab := hK s (max t₀ t₁) (hsr.trans_le (ht₀.trans (le_max_left _ _))) hslab
    letI : PreconnectedSpace M :=
      hKslab.preconnectedSpace (hsr.trans_le (ht₀.trans (le_max_left _ _)))
    (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₀ (le_max_left _ _) x₀)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₁ (le_max_right _ _) x₁)).toReal
        ≤ D * Real.sqrt (r - s) →
    (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
        (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.base.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (weightedKernelComparisonSharpConstant (Module.finrank ℝ E)
        α₀ α₁ (-A) D ((D : ℝ) ^ 2)
        (kernelComparisonTimeScale (Module.finrank ℝ E) A * (α₀ - α₁) / (1 - α₀)) *
          Real.exp (-(α₀ - α₁) * pointedNashEntropy S.base.metric K s t₀ x₀)) •
        (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
          (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.base.metric K s t₀ x₀ y)))
    := by
  classical
  by_cases hn : Module.finrank ℝ E = 0
  · dsimp only
    intro hW
    have hab := hsr.trans_le (ht₀.trans (le_max_left t₀ t₁))
    have hKs := hK s (max t₀ t₁) hab hslab
    rw [pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace hn hKs le_rfl
      (hsr.trans_le ht₀) (le_max_left _ _) x₀, mul_zero, Real.exp_zero, mul_one]
    rw [weightedKernelMeasures_eq_of_finrank_eq_zero (α₀ := α₀) (α₁ := α₁) hn hKs le_rfl
      (hsr.trans_le ht₀) (le_max_left _ _) (hsr.trans_le ht₁) (le_max_right _ _) x₀ x₁]
    intro B
    rw [Measure.smul_apply, smul_eq_mul]
    apply le_mul_of_one_le_left'
    simpa only [hn, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (one_le_weightedKernelComparisonSharpConstant_zero (-A) D (D ^ 2)
        (kernelComparisonTimeScale 0 A * (α₀ - α₁) / (1 - α₀)) α₀ α₁ hα hα₀ D.2)
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact weighted_kernel_measure_comparison_sharp_bound_on_interval hα hα₀ A D S
      hinterval hregular hflow hK hsr ht₀ ht₁ hslab x₀ x₁ hR hL0 hL1

end RicciFlow.Bamler.Structure
