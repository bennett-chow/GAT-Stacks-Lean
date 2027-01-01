/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStatic

/-! # An explicit scale-normalized variant of almost staticity

The arXiv v2 predicate IsAlmostStatic is retained unchanged. This separate
predicate replaces its scalar-mean bound by r² * ∫ R dν ≤ ε, exactly the
bound obtained by transporting the unit-radius definition. The working
companion records the source discrepancy; the two predicates agree at r=1.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scale-normalized almost-static condition. Only the scalar-mean
normalization differs from the literal source predicate. -/
structure IsScaleNormalizedAlmostStatic {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) : Prop where
  epsilon_pos : 0 < ε
  epsilon_lt_one : ε < 1
  radius_pos : 0 < r
  time_domain : Icc (splittingStart T ε r) T ⊆ J.carrier
  ricci_energy : staticRicciEnergy S.base.metric K T ε r p ≤ ENNReal.ofReal ε
  scalar_upper : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
    r ^ 2 * (∫ x, metricScalarAt (S.base.metric t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε
  scalar_lower : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), ∀ x,
    -ε * r⁻¹ ^ 2 ≤ metricScalarAt (S.base.metric t) x

/-- At unit radius the scale-normalized and literal definitions agree
field for field, so every verified unit-radius result remains applicable. -/
theorem isScaleNormalizedAlmostStatic_one_iff
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (T ε : ℝ) (p : M) :
    IsScaleNormalizedAlmostStatic S K T ε 1 p ↔ IsAlmostStatic S K T ε 1 p := by
  constructor <;> intro h
  · refine ⟨h.epsilon_pos, h.epsilon_lt_one, h.radius_pos, h.time_domain,
      h.ricci_energy, ?_, h.scalar_lower⟩
    intro t ht
    simpa only [one_pow, one_mul] using h.scalar_upper t ht
  · refine ⟨h.epsilon_pos, h.epsilon_lt_one, h.radius_pos, h.time_domain,
      h.ricci_energy, ?_, h.scalar_lower⟩
    intro t ht
    simpa only [one_pow, one_mul] using h.scalar_upper t ht

/-- Increasing the tolerance restricts the band and preserves the
scale-normalized condition at the same radius. -/
theorem IsScaleNormalizedAlmostStatic.mono
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T δ ε r : ℝ} {p : M}
    (h : IsScaleNormalizedAlmostStatic S K T δ r p) (hδε : δ ≤ ε) (hε : ε < 1) :
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hband := Icc_subset_Icc hstart hend
  refine ⟨h.epsilon_pos.trans_le hδε, hε, h.radius_pos,
    (Icc_subset_Icc hstart le_rfl).trans h.time_domain, ?_, ?_, ?_⟩
  · exact (mul_le_mul_right (lintegral_mono_set hband) _).trans
      (h.ricci_energy.trans (ENNReal.ofReal_le_ofReal hδε))
  · intro t ht
    exact (h.scalar_upper t (hband ht)).trans hδε
  · intro t ht x
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hδε) (sq_nonneg r⁻¹)).trans
      (h.scalar_lower t (hband ht) x)

end RicciFlow.Bamler.Structure
