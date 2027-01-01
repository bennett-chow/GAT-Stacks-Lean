/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled
import RicciFlow.Bamler.Structure.KernelPowerComparison

/-!
# Normalized weighted conjugate-kernel measure comparison

This is the weighted measure conclusion of Bamler III
`Prop_inheriting_bounds` at reference time zero and comparison time one,
with a common-reference entropy lower bound. All normalization factors
are bounded uniformly, also for negative weight exponents.
-/

set_option autoImplicit false
noncomputable section
universe u
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Uniform domination of the actual conjugate measures with their kernel
potential weights. Both weight exponents may be negative. The entropy
alternative uses the same reference time zero at either pole. -/
theorem weighted_kernel_measure_comparison_unit_bound
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (Rmin Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (((1 - α₀) / (1 - α₁)) / (1 - (1 - α₀) / (1 - α₁))) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 Rmin : ℝ) ^ 2 * L1 ≤ 1) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (_ : IsSolutionOn S)
      (K : KernelFunction M) (a b : ℝ)
      (hK : IsEvolvingHeatKernel S.family.metric a b K)
      (_ : MetricFamilyLocallySmoothOn S.family.metric a b)
      (_ : Ioo a b ⊆ J.regular) (_ : Icc a b ⊆ J.carrier) (ha : a ≤ 0)
      (t₀ t₁ : ℝ) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁)
      (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
      (∀ y, Rmin ≤ metricScalarAt (S.family.metric 0) y) →
      t₀ - 1 ≤ L0 → t₁ - 1 ≤ L1 →
      (riemannianWassersteinOne (S.family.metric 1)
        (conjugateKernelProbability S.family.metric K hK
          (ha.trans (by norm_num)) ht₀ ht₀b x₀)
        (conjugateKernelProbability S.family.metric K hK
          (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal ≤ D →
      (-Y ≤ pointedNashEntropy S.family.metric K 0 t₀ x₀ ∨
        -Y ≤ pointedNashEntropy S.family.metric K 0 t₁ x₁) →
      (conjugateKernelMeasure S.family.metric K t₁ x₁ 0).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
            kernelPotential S.family.metric K 0 t₁ x₁ y))) ≤
        ENNReal.ofReal (weightedKernelComparisonConstant (Module.finrank ℝ E)
          α₀ α₁ Rmin Y D L0 L1) • (conjugateKernelMeasure S.family.metric K t₀ x₀ 0).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
            kernelPotential S.family.metric K 0 t₀ x₀ y))) := by
  intro M _ _ _ _ _ _ J S hS K a b hK hg hflow hcarrier ha
    t₀ t₁ ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN
  exact weighted_kernel_measure_comparison_bound hα hα₀ Rmin Y D L0 L1 hsmall
    S hS hK hg hflow hcarrier ha (by norm_num : (0 : ℝ) < 1)
    ht₀ ht₁ ht₀b ht₁b x₀ x₁ (by simpa using hR)
    (by simpa using hL0) (by simpa using hL1) (by simpa using hW) hN

/-- Existential form of the explicit continuous weighted comparison. -/
theorem exists_weighted_kernel_measure_comparison_unit
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (Rmin Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (((1 - α₀) / (1 - α₁)) / (1 - (1 - α₀) / (1 - α₁))) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 Rmin : ℝ) ^ 2 * L1 ≤ 1) :
    ∃ C > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J) (_ : IsSolutionOn S)
      (K : KernelFunction M) (a b : ℝ)
      (hK : IsEvolvingHeatKernel S.family.metric a b K)
      (_ : MetricFamilyLocallySmoothOn S.family.metric a b)
      (_ : Ioo a b ⊆ J.regular) (_ : Icc a b ⊆ J.carrier) (ha : a ≤ 0)
      (t₀ t₁ : ℝ) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁)
      (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M),
      (∀ y, Rmin ≤ metricScalarAt (S.family.metric 0) y) →
      t₀ - 1 ≤ L0 → t₁ - 1 ≤ L1 →
      (riemannianWassersteinOne (S.family.metric 1)
        (conjugateKernelProbability S.family.metric K hK
          (ha.trans (by norm_num)) ht₀ ht₀b x₀)
        (conjugateKernelProbability S.family.metric K hK
          (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal ≤ D →
      (-Y ≤ pointedNashEntropy S.family.metric K 0 t₀ x₀ ∨
        -Y ≤ pointedNashEntropy S.family.metric K 0 t₁ x₁) →
      (conjugateKernelMeasure S.family.metric K t₁ x₁ 0).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (α₁ *
            kernelPotential S.family.metric K 0 t₁ x₁ y))) ≤
        ENNReal.ofReal C • (conjugateKernelMeasure S.family.metric K t₀ x₀ 0).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (α₀ *
            kernelPotential S.family.metric K 0 t₀ x₀ y))) := by
  exact ⟨weightedKernelComparisonConstant (Module.finrank ℝ E) α₀ α₁ Rmin Y D L0 L1,
    weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _,
    weighted_kernel_measure_comparison_unit_bound hα hα₀ Rmin Y D L0 L1 hsmall⟩

end RicciFlow.Bamler.Structure
