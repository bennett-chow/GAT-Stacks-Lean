/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelPowerComparisonScaled

/-!
# The normalized geometric kernel power comparison

This assembles the Gaussian profile, entropy variation near a center, center
mass and distance bounds, and the corrected annular estimate. It is the
normalized kernel inequality in Bamler III `Prop_inheriting_bounds`, with
earlier reference time zero and comparison time one. All analytic inputs
come from the same actual Ricci-flow kernel. The entropy lower bound here
is at the common reference time and the second pole.
-/

set_option autoImplicit false
noncomputable section
universe u
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- A uniform kernel power comparison on a compact connected Ricci flow at
reference time zero and comparison time one. Time-gap budgets and the
Wasserstein budget are fixed before the manifold, flow, kernel and poles.
The second pole's Nash entropy is bounded below at the same reference zero. -/
theorem kernel_power_comparison_unit_bound
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (Rmin Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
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
          (ha.trans (by norm_num)) ht₁ ht₁b x₁)).toReal
        ≤ D →
      -Y ≤ pointedNashEntropy S.family.metric K 0 t₁ x₁ →
      ∀ y, K x₁ t₁ y 0 ≤
        kernelPowerComparisonConstant (Module.finrank ℝ E) l Rmin Y D L0 L1 *
          (K x₀ t₀ y 0) ^ l := by
  intro M _ _ _ _ _ _ J S hS K a b hK hg hflow hcarrier ha
    t₀ t₁ ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN y
  have h := normalized_kernel_power_comparison_bound hl0 hl1 Rmin Y D L0 L1 hsmall
    S hS hK hg hflow hcarrier ha (by norm_num : (0 : ℝ) < 1)
    ht₀ ht₁ ht₀b ht₁b x₀ x₁ (by simpa using hR)
    (by simpa using hL0) (by simpa using hL1) (by simpa using hW) hN y
  simpa only [sub_zero, Real.one_rpow, one_mul] using h

/-- Existential form of the explicit normalized kernel power bound. -/
theorem exists_kernel_power_comparison_unit
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (Rmin Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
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
      -Y ≤ pointedNashEntropy S.family.metric K 0 t₁ x₁ →
      ∀ y, K x₁ t₁ y 0 ≤ C * (K x₀ t₀ y 0) ^ l := by
  exact ⟨kernelPowerComparisonConstant (Module.finrank ℝ E) l Rmin Y D L0 L1,
    kernelPowerComparisonConstant_pos _ _ _ _ _ _ _,
    kernel_power_comparison_unit_bound hl0 hl1 Rmin Y D L0 L1 hsmall⟩

/-- The normalized comparison needs a common-reference entropy lower bound
at only one of the two poles. The ordered Nash comparison transfers a bound
from the first pole to the second with a uniform loss. -/
theorem kernel_power_comparison_unit_bound_of_entropy_or
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (Rmin Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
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
      ∀ y, K x₁ t₁ y 0 ≤
        kernelPowerComparisonOrConstant (Module.finrank ℝ E) l Rmin Y D L0 L1 *
          (K x₀ t₀ y 0) ^ l := by
  intro M _ _ _ _ _ _ J S hS K a b hK hg hflow hcarrier ha
    t₀ t₁ ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN y
  have h := normalized_kernel_power_comparison_bound_of_entropy_or
    hl0 hl1 Rmin Y D L0 L1 hsmall S hS hK hg hflow hcarrier ha
    (by norm_num : (0 : ℝ) < 1) ht₀ ht₁ ht₀b ht₁b x₀ x₁ (by simpa using hR)
    (by simpa using hL0) (by simpa using hL1) (by simpa using hW) hN y
  simpa only [sub_zero, Real.one_rpow, one_mul] using h

/-- Uniform existential comparison with a common-reference entropy lower
bound at either pole, derived from the explicit continuous coefficient. -/
theorem exists_kernel_power_comparison_unit_of_entropy_or
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (Rmin Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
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
      ∀ y, K x₁ t₁ y 0 ≤ C * (K x₀ t₀ y 0) ^ l := by
  exact ⟨kernelPowerComparisonOrConstant (Module.finrank ℝ E) l Rmin Y D L0 L1,
    kernelPowerComparisonOrConstant_pos _ _ _ _ _ _ _,
    kernel_power_comparison_unit_bound_of_entropy_or hl0 hl1 Rmin Y D L0 L1 hsmall⟩

end RicciFlow.Bamler.Structure
