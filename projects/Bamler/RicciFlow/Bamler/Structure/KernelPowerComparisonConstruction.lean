/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelPowerComparison
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-!
# Uniform power comparison for the constructed Ricci-flow kernel

The constant is chosen before the compact manifold and Ricci flow. One
canonical kernel on the regular-time slab is then fixed before all poles.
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

/-- The normalized power comparison for the actual constructed kernel,
assuming a common-reference entropy bound at either pole. No kernel or
analytic estimate is an input. The closed slab lies in the regular times. -/
theorem exists_compactHeatKernel_power_comparison_unit
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (Rmin Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 Rmin : ℝ) ^ 2 * L1 ≤ 1) :
    ∃ C > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
      (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular) (ha : a ≤ 0),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
      ∀ (t₀ t₁ : ℝ) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁)
        (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
        (∀ y, Rmin ≤ metricScalarAt (S.base.metric 0) y) →
        t₀ - 1 ≤ L0 → t₁ - 1 ≤ L1 →
        (riemannianWassersteinOne (S.base.metric 1)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₀ ht₀b x₀)
          (conjugateKernelProbability S.base.metric K hK
            (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal ≤ D →
        (-Y ≤ pointedNashEntropy S.base.metric K 0 t₀ x₀ ∨
          -Y ≤ pointedNashEntropy S.base.metric K 0 t₁ x₁) →
        ∀ y, K x₁ t₁ y 0 ≤ C * (K x₀ t₀ y 0) ^ l := by
  obtain ⟨C, hC, hcomp⟩ := exists_kernel_power_comparison_unit_of_entropy_or (I := I)
    hl0 hl1 Rmin Y D L0 L1 hsmall
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ J S hS a b hab hJ ha
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
  dsimp only
  exact hcomp M J S hS _ a b hK hg (Ioo_subset_Icc_self.trans hJ)
    (hJ.trans J.regular_subset) ha

end RicciFlow.Bamler.Structure
