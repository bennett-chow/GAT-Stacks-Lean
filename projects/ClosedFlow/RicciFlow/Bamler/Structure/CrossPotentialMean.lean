/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelPowerComparisonScaled
import RicciFlow.Bamler.Entropy.KernelPotentialComparison

/-! # Cross-pole potential means from actual transport and entropy data -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The potential at the first pole, averaged using the second pole's
conjugate measure, is uniformly bounded by dimensionless comparison data.
Both the pointwise potential comparison and the Nash upper bound are derived.
This is the initial-moment mechanism in Bamler III `eq_f1int`. -/
theorem integral_cross_potential_le_of_wassersteinOne_le
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (R Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hR : ∀ y, R / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.family.metric r)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₀ ht₀b x₀)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₁ ht₁b x₁)).toReal
        ≤ D * Real.sqrt (r - s))
    (hN : -Y ≤ pointedNashEntropy S.family.metric K s t₀ x₀ ∨
      -Y ≤ pointedNashEntropy S.family.metric K s t₁ x₁) :
    (∫ y, kernelPotential S.family.metric K s t₀ x₀ y
      ∂conjugateKernelMeasure S.family.metric K t₁ x₁ s) ≤
      ((Module.finrank ℝ E : ℝ) / 2 +
        Real.log (kernelPowerComparisonOrConstant (Module.finrank ℝ E) l R Y D L0 L1) +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L1))) / l := by
  have hpow := normalized_kernel_power_comparison_bound_of_entropy_or hl0 hl1 R Y D L0 L1
    hsmall S hS hK hg hflow hcarrier has hsr ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN
  have hh := integral_kernelPotential_le_of_normalized_kernel_power hK has hsr ht₀ ht₁
    ht₀b ht₁b (kernelPowerComparisonOrConstant_pos _ _ _ _ _ _ _) hl0 L1 hL1 x₀ x₁ hpow
  have hn := pointedNashEntropy_nonpos S hS hK hg ht₁b
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le ht₁b⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans ht₁b⟩)
    (show t₁ - s ∈ Ioc (0 : ℝ) (t₁ - a) from
      ⟨sub_pos.mpr (hsr.trans_le ht₁), sub_le_sub_left has t₁⟩) x₁
  simp only [sub_sub_cancel] at hn
  exact hh.trans (div_le_div_of_nonneg_right (by linarith only [hn]) hl0.le)

end RicciFlow.Bamler.Structure
