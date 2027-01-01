/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarMonotonicityThreshold

/-! # Almost monotonicity of the scalar-curvature expectation

The one-sided conclusion of Bamler III `Prop_scalar curvature_almost_ss`,
with an explicit uniform positive threshold and arbitrary base scale.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar-curvature expectation satisfies a uniform vanishing-error
comparison for all ordered times in the target band. -/
theorem IsAlmostSelfsimilar.integral_tau_scalar_le_add_error
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y t₁ t₂ : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht₁ : t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht₂ : t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (horder : t₁ ≤ t₂) :
    (∫ x, (T - t₁) * metricScalarAt (S.family.metric t₁) x
      ∂conjugateKernelMeasure S.family.metric K T p t₁) ≤
    (∫ x, (T - t₂) * metricScalarAt (S.family.metric t₂) x
      ∂conjugateKernelMeasure S.family.metric K T p t₂) +
      scalarAlmostMonotonicityError (Module.finrank ℝ E) Y ε δ := by
  have hroot : 0 < Real.sqrt δ := Real.sqrt_pos.mpr h.epsilon_pos
  have hh := h.integral_tau_scalar_le_add_young hS hK hg ha hTb hflow hcarrier hε hsmall
    hroot hanchor ht₁ ht₂ horder
  have hcancel : 3 * δ / Real.sqrt δ = 3 * Real.sqrt δ := by
    apply (div_eq_iff hroot.ne').mpr
    nlinarith only [Real.sq_sqrt h.epsilon_pos.le]
  rw [hcancel] at hh
  dsimp only [scalarAlmostMonotonicityError]
  nlinarith only [hh]

/-- Bamler III `Prop_scalar curvature_almost_ss`: on the exact target band,
the earlier expectation is at most the later expectation plus ε. The
threshold depends only on dimension, entropy bound, and ε. -/
theorem IsAlmostSelfsimilar.integral_tau_scalar_le_add_epsilon
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y t₁ t₂ : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε)
    (hsmall : δ ≤ scalarAlmostMonotonicityThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht₁ : t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht₂ : t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (horder : t₁ ≤ t₂) :
    (∫ x, (T - t₁) * metricScalarAt (S.family.metric t₁) x
      ∂conjugateKernelMeasure S.family.metric K T p t₁) ≤
    (∫ x, (T - t₂) * metricScalarAt (S.family.metric t₂) x
      ∂conjugateKernelMeasure S.family.metric K T p t₂) + ε := by
  by_cases hε₁ : ε < 1
  · have hh := h.integral_tau_scalar_le_add_error hS hK hg ha hTb hflow hcarrier ⟨hε, hε₁⟩
      (hsmall.trans (min_le_left _ _)) hanchor ht₁ ht₂ horder
    exact hh.trans (add_le_add le_rfl
      (scalarAlmostMonotonicityError_le_of_le_threshold (Module.finrank ℝ E) Y hε hsmall))
  · have hlarge : 1 ≤ ε := le_of_not_gt hε₁
    have hinv : ε⁻¹ ≤ ε := ((inv_le_one₀ hε).mpr hlarge).trans hlarge
    have ht : t₂ ≤ t₁ := by
      have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      dsimp only [splittingStart, splittingEnd] at ht₁ ht₂
      linarith only [ht₁.1, ht₂.2, hh]
    have heq := le_antisymm horder ht
    subst t₂
    exact le_add_of_nonneg_right hε.le

end RicciFlow.Bamler.Structure
