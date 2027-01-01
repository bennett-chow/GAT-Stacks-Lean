/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled
import RicciFlow.Bamler.Structure.KernelComparisonConstants
import RicciFlow.Bamler.Structure.EntropyScaleChange
import RicciFlow.Bamler.Structure.PrintedComparisonCoefficient
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-!
# Weighted comparison for the constructed Ricci-flow kernel

This proves the arbitrary-scale weighted measure estimate with the source's time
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

/-- The arbitrary-scale weighted conjugate-measure comparison for the
canonical kernel of a compact connected Ricci flow on a regular-time slab.
The same explicit continuous coefficient works at every positive scale. -/
theorem compactHeatKernel_weighted_comparison_bound
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1) (A Y : ℝ) (D : ℝ≥0) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
      (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
      ∀ (s r : ℝ) (has : a ≤ s) (hsr : s < r)
        (t₀ t₁ : ℝ) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
        (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
        (∀ y, -A / (r - s) ≤ metricScalarAt (S.base.metric s) y) →
        t₀ - r ≤ (D : ℝ) ^ 2 * (r - s) →
        t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
          (α₀ - α₁) / (1 - α₀) * (r - s) →
        (riemannianWassersteinOne (S.base.metric r)
          (conjugateKernelProbability S.base.metric K hK
            (has.trans hsr.le) ht₀ ht₀b x₀)
          (conjugateKernelProbability S.base.metric K hK
            (has.trans hsr.le) ht₁ ht₁b x₁)).toReal ≤ D * Real.sqrt (r - s) →
        (-Y ≤ pointedNashEntropy S.base.metric K s t₀ x₀ ∨
          -Y ≤ pointedNashEntropy S.base.metric K s t₁ x₁) →
        (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
              kernelPotential S.base.metric K s t₁ x₁ y))) ≤
          ENNReal.ofReal (structureComparisonConstant (Module.finrank ℝ E) A Y D α₀ α₁) •
            (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
              kernelPotential S.base.metric K s t₀ x₀ y))) := by
  let L1 : ℝ≥0 := ⟨kernelComparisonTimeScale (Module.finrank ℝ E) A *
    (α₀ - α₁) / (1 - α₀),
    (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _) (sub_pos.mpr hα))
      (sub_pos.mpr hα₀)).le⟩
  intro M _ _ _ _ _ _ J S hS a b hab hJ
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
  dsimp only
  intro s r has hsr t₀ t₁ ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN
  have hcomp := weighted_kernel_measure_comparison_bound hα hα₀ (-A) Y D (D ^ 2) L1
    (kernelComparisonTimeScale_weight_bound _ _ hα hα₀) S hS hK hg
    (Ioo_subset_Icc_self.trans hJ) (hJ.trans J.regular_subset)
    has hsr ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR (by simpa only [NNReal.coe_pow] using hL0) hL1 hW hN
  simp only [NNReal.coe_pow] at hcomp
  convert hcomp using 1 <;> rfl

/-- The arbitrary-scale comparison with the second entropy gap exactly as
printed in Bamler III. The domain condition on its earlier reference occurs
only in the branch using the second pole. -/
theorem compactHeatKernel_weighted_comparison_bound_printed_entropy
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1) (A D : ℝ≥0) (Y : ℝ) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
      (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
      ∀ (s r : ℝ) (has : a ≤ s) (hsr : s < r)
        (t₀ t₁ : ℝ) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
        (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
        (∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.base.metric s) y) →
        t₀ - r ≤ (D : ℝ) ^ 2 * (r - s) →
        t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
          (α₀ - α₁) / (1 - α₀) * (r - s) →
        (riemannianWassersteinOne (S.base.metric r)
          (conjugateKernelProbability S.base.metric K hK
            (has.trans hsr.le) ht₀ ht₀b x₀)
          (conjugateKernelProbability S.base.metric K hK
            (has.trans hsr.le) ht₁ ht₁b x₁)).toReal ≤ D * Real.sqrt (r - s) →
        (-Y ≤ pointedNashEntropy S.base.metric K s t₀ x₀ ∨
          (a ≤ t₁ - (t₀ - s) ∧ -Y ≤ pointedNashEntropy S.base.metric K (t₁ - (t₀ - s)) t₁ x₁)) →
        (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
              kernelPotential S.base.metric K s t₁ x₁ y))) ≤
          ENNReal.ofReal (structureComparisonPrintedConstant
            (Module.finrank ℝ E) A Y D α₀ α₁) •
            (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
            (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
              kernelPotential S.base.metric K s t₀ x₀ y))) := by
  let L1 : ℝ≥0 := ⟨kernelComparisonTimeScale (Module.finrank ℝ E) A *
    (α₀ - α₁) / (1 - α₀),
    (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _) (sub_pos.mpr hα))
      (sub_pos.mpr hα₀)).le⟩
  let loss := entropyScaleChangeLoss (Module.finrank ℝ E) A L1
  have hloss : 0 ≤ loss := entropyScaleChangeLoss_nonneg _ _ _
  have hcomp := compactHeatKernel_weighted_comparison_bound (I := I)
    hα hα₀ A (Y + loss) D
  intro M _ _ _ _ _ _ J S hS a b hab hJ
  dsimp only
  intro s r has hsr t₀ t₁ ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN
  apply hcomp M J S hS a b hab hJ s r has hsr t₀ t₁ ht₀ ht₁ ht₀b ht₁b
    x₀ x₁ hR hL0 hL1 hW
  rcases hN with hN | ⟨hscale, hN⟩
  · exact Or.inl (by linarith only [hN, hloss])
  · apply Or.inr
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
    exact pointedNashEntropy_ge_of_scale_bound S hS hK hg
      (Ioo_subset_Icc_self.trans hJ) (hJ.trans J.regular_subset)
      has hsr ht₀ ht₁ ht₁b hscale A L1 hR hL1 x₁ Y hN

end RicciFlow.Bamler.Structure
