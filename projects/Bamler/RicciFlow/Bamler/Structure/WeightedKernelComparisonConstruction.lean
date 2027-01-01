/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedKernelComparison
import RicciFlow.Bamler.Structure.KernelComparisonConstants
import RicciFlow.Bamler.Structure.EntropyScaleChange
import RicciFlow.Bamler.Structure.PrintedComparisonCoefficient
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-!
# Weighted comparison for the constructed Ricci-flow kernel

This closes the unit-time weighted measure estimate with the source's time
ratio and an explicit continuous threshold. Separate theorems accept the
common-reference entropy bound or the printed different-scale alternative
with its actual domain requirement. The constant is uniform over manifolds and flows.
-/

set_option autoImplicit false
noncomputable section
universe u
open Set Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- The weighted conjugate-measure comparison at unit time scale, for the
canonical kernel of a compact connected Ricci flow on a regular-time slab.
The time threshold depends only on dimension and the scalar parameter. -/
theorem compactHeatKernel_weighted_comparison_unit_bound
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1) (A Y : ℝ) (D : ℝ≥0) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
      (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular) (ha : a ≤ 0),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
      ∀ (t₀ t₁ : ℝ) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁)
        (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
        (∀ y, -A ≤ metricScalarAt (S.base.metric 0) y) →
        t₀ - 1 ≤ (D : ℝ) ^ 2 →
        t₁ - 1 ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
          (α₀ - α₁) / (1 - α₀) →
        (riemannianWassersteinOne (S.base.metric 1)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₀ ht₀b x₀)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal ≤ D →
        (-Y ≤ pointedNashEntropy S.base.metric K 0 t₀ x₀ ∨
          -Y ≤ pointedNashEntropy S.base.metric K 0 t₁ x₁) →
        (conjugateKernelMeasure S.base.metric K t₁ x₁ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
              kernelPotential S.base.metric K 0 t₁ x₁ y))) ≤
          ENNReal.ofReal (structureComparisonConstant (Module.finrank ℝ E) A Y D α₀ α₁) •
            (conjugateKernelMeasure S.base.metric K t₀ x₀ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
              kernelPotential S.base.metric K 0 t₀ x₀ y))) := by
  let L1 : ℝ≥0 := ⟨kernelComparisonTimeScale (Module.finrank ℝ E) A *
    (α₀ - α₁) / (1 - α₀),
    (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _) (sub_pos.mpr hα))
      (sub_pos.mpr hα₀)).le⟩
  have hcomp := weighted_kernel_measure_comparison_unit_bound (I := I)
    hα hα₀ (-A) Y D (D ^ 2) L1 (kernelComparisonTimeScale_weight_bound _ _ hα hα₀)
  intro M _ _ _ _ _ _ J S hS a b hab hJ ha
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
  dsimp only
  exact hcomp M J S hS _ a b hK hg (Ioo_subset_Icc_self.trans hJ)
    (hJ.trans J.regular_subset) ha

/-- Existential form of the constructed-kernel weighted comparison, using
the explicit positive continuous source-parameter coefficient. -/
theorem exists_compactHeatKernel_weighted_comparison_unit
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1) (A Y : ℝ) (D : ℝ≥0) :
    ∃ C > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
      (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular) (ha : a ≤ 0),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
      ∀ (t₀ t₁ : ℝ) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁)
        (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
        (∀ y, -A ≤ metricScalarAt (S.base.metric 0) y) →
        t₀ - 1 ≤ (D : ℝ) ^ 2 →
        t₁ - 1 ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
          (α₀ - α₁) / (1 - α₀) →
        (riemannianWassersteinOne (S.base.metric 1)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₀ ht₀b x₀)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal ≤ D →
        (-Y ≤ pointedNashEntropy S.base.metric K 0 t₀ x₀ ∨
          -Y ≤ pointedNashEntropy S.base.metric K 0 t₁ x₁) →
        (conjugateKernelMeasure S.base.metric K t₁ x₁ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
              kernelPotential S.base.metric K 0 t₁ x₁ y))) ≤
          ENNReal.ofReal C • (conjugateKernelMeasure S.base.metric K t₀ x₀ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
              kernelPotential S.base.metric K 0 t₀ x₀ y))) := by
  exact ⟨structureComparisonConstant (Module.finrank ℝ E) A Y D α₀ α₁,
    structureComparisonConstant_pos _ _ _ _ _ _,
    compactHeatKernel_weighted_comparison_unit_bound hα hα₀ A Y D⟩

/-- The unit-time comparison with the second entropy scale exactly as printed
in Bamler III. Its earlier reference must lie in the kernel's domain; that
requirement is included only in the branch using the printed second pole. -/
theorem compactHeatKernel_weighted_comparison_unit_bound_printed_entropy
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1) (A D : ℝ≥0) (Y : ℝ) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
      (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular) (ha : a ≤ 0),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
      ∀ (t₀ t₁ : ℝ) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁)
        (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
        (∀ y, -(A : ℝ) ≤ metricScalarAt (S.base.metric 0) y) →
        t₀ - 1 ≤ (D : ℝ) ^ 2 →
        t₁ - 1 ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
          (α₀ - α₁) / (1 - α₀) →
        (riemannianWassersteinOne (S.base.metric 1)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₀ ht₀b x₀)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal ≤ D →
        (-Y ≤ pointedNashEntropy S.base.metric K 0 t₀ x₀ ∨
          (a ≤ t₁ - t₀ ∧ -Y ≤ pointedNashEntropy S.base.metric K (t₁ - t₀) t₁ x₁)) →
        (conjugateKernelMeasure S.base.metric K t₁ x₁ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
              kernelPotential S.base.metric K 0 t₁ x₁ y))) ≤
          ENNReal.ofReal (structureComparisonPrintedConstant
            (Module.finrank ℝ E) A Y D α₀ α₁) •
            (conjugateKernelMeasure S.base.metric K t₀ x₀ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
              kernelPotential S.base.metric K 0 t₀ x₀ y))) := by
  let L1 : ℝ≥0 := ⟨kernelComparisonTimeScale (Module.finrank ℝ E) A *
    (α₀ - α₁) / (1 - α₀),
    (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _) (sub_pos.mpr hα))
      (sub_pos.mpr hα₀)).le⟩
  let loss := entropyScaleChangeLoss (Module.finrank ℝ E) A L1
  have hloss : 0 ≤ loss := entropyScaleChangeLoss_nonneg _ _ _
  have hcomp := compactHeatKernel_weighted_comparison_unit_bound (I := I)
    hα hα₀ A (Y + loss) D
  intro M _ _ _ _ _ _ J S hS a b hab hJ ha
  dsimp only
  intro t₀ t₁ ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN
  apply hcomp M J S hS a b hab hJ ha t₀ t₁ ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW
  rcases hN with hN | ⟨hscale, hN⟩
  · exact Or.inl (by linarith only [hN, hloss])
  · apply Or.inr
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
    exact pointedNashEntropy_zero_ge_of_scale_bound S hS hK hg
      (Ioo_subset_Icc_self.trans hJ) (hJ.trans J.regular_subset)
      ha ht₀ ht₁ ht₁b hscale A L1 hR hL1 x₁ Y hN

/-- Existential form with the printed entropy scale and an explicit positive
continuous coefficient. Its earlier-reference domain condition is preserved. -/
theorem exists_compactHeatKernel_weighted_comparison_unit_printed_entropy
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1) (A D : ℝ≥0) (Y : ℝ) :
    ∃ C > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
      (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular) (ha : a ≤ 0),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
      ∀ (t₀ t₁ : ℝ) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁)
        (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
        (∀ y, -(A : ℝ) ≤ metricScalarAt (S.base.metric 0) y) →
        t₀ - 1 ≤ (D : ℝ) ^ 2 →
        t₁ - 1 ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
          (α₀ - α₁) / (1 - α₀) →
        (riemannianWassersteinOne (S.base.metric 1)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₀ ht₀b x₀)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal ≤ D →
        (-Y ≤ pointedNashEntropy S.base.metric K 0 t₀ x₀ ∨
          (a ≤ t₁ - t₀ ∧ -Y ≤ pointedNashEntropy S.base.metric K (t₁ - t₀) t₁ x₁)) →
        (conjugateKernelMeasure S.base.metric K t₁ x₁ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
              kernelPotential S.base.metric K 0 t₁ x₁ y))) ≤
          ENNReal.ofReal C • (conjugateKernelMeasure S.base.metric K t₀ x₀ 0).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
              kernelPotential S.base.metric K 0 t₀ x₀ y))) := by
  exact ⟨structureComparisonPrintedConstant (Module.finrank ℝ E) A Y D α₀ α₁,
    structureComparisonPrintedConstant_pos _ _ _ _ _ _,
    compactHeatKernel_weighted_comparison_unit_bound_printed_entropy hα hα₀ A D Y⟩

end RicciFlow.Bamler.Structure
