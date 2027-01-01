/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.Sard
import DifferentialGeometry.Topology.Morse.CriticalPoints
import RicciFlow.Geometry.Manifold.RegularSuperlevel

/-!
# Compact null sets of critical values for scalar functions

Sard concerns the measure of critical values, not the volume of the critical
point set. Compact support allows one compact null exceptional set containing
zero and any prescribed endpoint value. Every remaining positive superlevel has
compact closure and the smooth regular boundary of the same scalar function.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Critical values from a compact subset form a compact Lebesgue-null set. -/
theorem compact_null_critical_values {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {K : Set M} (hK : IsCompact K) :
    IsCompact (f '' {x | x ∈ K ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0}) ∧
      volume (f '' {x | x ∈ K ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0}) = 0 := by
  have hclosed : IsClosed {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0} :=
    DifferentialGeometry.Topology.Morse.isClosed_criticalPoints_of_contMDiff_one f
      (hf.of_le (by simp))
  refine ⟨(hK.inter_right hclosed).image hf.continuous, ?_⟩
  apply measure_mono_null _ (hf.sard_of_isCompact hK volume)
  rintro y ⟨x, ⟨hxK, hx⟩, rfl⟩
  refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
  rw [hx]
  change ¬ Function.Surjective (0 : E →L[ℝ] ℝ)
  intro hs
  obtain ⟨v, hv⟩ := hs 1
  simp only [zero_apply, zero_ne_one] at hv

/-- One compact null set contains all critical values and both chosen endpoint
values. Every positive value outside it gives the actual compact regular
superlevel. The parameter A can be chosen to be max f by the consumer. -/
theorem exists_compact_null_regular_values {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) (A : ℝ) :
    ∃ N : Set ℝ, IsCompact N ∧ volume N = 0 ∧ 0 ∈ N ∧ A ∈ N ∧
      (∀ r ∉ N, ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      ∀ r ∉ N, 0 < r →
        IsOpen {x | r < f x} ∧
        IsCompact (closure {x | r < f x}) ∧
        closure {x | r < f x} ⊆ tsupport f ∧
        closure {x | r < f x} = {x | r ≤ f x} ∧
        frontier {x | r < f x} = {x | f x = r} ∧
        RicciFlow.Geometry.Manifold.HasRegularBoundary I ∞ {x | r < f x} := by
  let B := f '' {x | x ∈ tsupport f ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0}
  obtain ⟨hBc, hBn⟩ := compact_null_critical_values hf hc
  let N : Set ℝ := B ∪ {0, A}
  have hN0 : (0 : ℝ) ∈ N := by simp [N]
  have hNA : A ∈ N := by simp [N]
  have hreg : ∀ r ∉ N, ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro r hr x hxr hcrit
    have hr0 : r ≠ 0 := fun h => hr (h ▸ hN0)
    apply hr
    apply Or.inl
    refine ⟨x, ⟨subset_tsupport f ?_, hcrit⟩, hxr⟩
    change f x ≠ 0
    rwa [hxr]
  refine ⟨N, hBc.union (isCompact_singleton.insert 0),
    measure_union_null hBn (by
      rw [← singleton_union]
      exact measure_union_null (measure_singleton 0) (measure_singleton A)),
    hN0, hNA, hreg, ?_⟩
  intro r hr hr0
  obtain ⟨hcompact, hsupport⟩ :=
    RicciFlow.Geometry.Manifold.isCompact_closure_strict_superlevel hc hr0
  exact ⟨isOpen_lt continuous_const hf.continuous, hcompact, hsupport,
    RicciFlow.Geometry.Manifold.closure_strict_superlevel_eq hf.continuous (hreg r hr),
    RicciFlow.Geometry.Manifold.frontier_strict_superlevel_eq hf.continuous (hreg r hr),
    RicciFlow.Geometry.Manifold.hasRegularBoundary_strict_superlevel hf (hreg r hr)⟩

end RicciFlow.Analysis.Manifold
