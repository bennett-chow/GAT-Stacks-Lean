/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Narrow convergence on a manifold from nonnegative compactly supported tests

This is the approximation step for applying the center-overlap argument in
stationary soliton coordinates. Regularity of each probability measure and
smooth separation of a compact set from the exterior of a relatively compact
open neighborhood provide the test functions.
-/

open Filter Set MeasureTheory Manifold TopologicalSpace Function
open scoped Topology ContDiff Manifold ENNReal

namespace BryantBlueprint.SphericalEnd

/-- Compact cutoffs in a test class detect weak convergence. The same criterion
works for smooth tests on manifolds and for functions smooth on orbifold lifts. -/
theorem tendsto_probabilityMeasure_of_compact_cutoffs
    {M T : Type*} [TopologicalSpace M] [MetrizableSpace M] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {test : (M → ℝ) → Prop}
    {l : Filter T} [l.IsCountablyGenerated]
    {μ : T → ProbabilityMeasure M} {ν : ProbabilityMeasure M}
    (hcut : ∀ (K U : Set M), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : M → ℝ, test φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (h : ∀ φ : M → ℝ, test φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      Tendsto (fun t => ∫ x, φ x ∂(μ t : Measure M)) l (𝓝 (∫ x, φ x ∂(ν : Measure M)))) :
    Tendsto μ l (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  apply le_of_forall_lt
  intro b hb
  obtain ⟨K, hKU, hK, hbK⟩ := hU.exists_lt_isCompact hb
  obtain ⟨φ, htest, hcont, hsup, hone, hsupport, hφ⟩ := hcut K U hK hU hKU
  have hnn : ∀ x, 0 ≤ φ x := fun x => (hφ x).1
  have hKint : (ν : Measure M) K ≤ ENNReal.ofReal (∫ x, φ x ∂(ν : Measure M)) :=
    (hcont.integrable_of_hasCompactSupport hsup).measure_le_integral
      (Eventually.of_forall hnn) (fun x hx => (hone hx).ge)
  have hupper (t : T) :
      ENNReal.ofReal (∫ x, φ x ∂(μ t : Measure M)) ≤ (μ t : Measure M) U :=
    integral_le_measure (fun x _ => (hφ x).2)
      (fun x hx => (Function.notMem_support.mp (fun h => hx (hsupport h))).le)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (h φ htest hsup hnn)
  obtain ⟨c, hbc, hc⟩ := exists_between hbK
  apply hbc.trans_le
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hlim.eventually_const_lt (hc.trans_le hKint)] with t ht
  exact (ht.trans_le (hupper t)).le

variable {E H M T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [MetrizableSpace M] [SigmaCompactSpace M]
  [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Convergence of integrals against nonnegative compactly supported smooth
functions implies weak convergence of probability measures on a manifold. -/
theorem tendsto_probabilityMeasure_of_contMDiff_tests
    {l : Filter T} [l.IsCountablyGenerated]
    {μ : T → ProbabilityMeasure M} {ν : ProbabilityMeasure M}
    (h : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      Tendsto (fun t => ∫ x, φ x ∂(μ t : Measure M)) l (𝓝 (∫ x, φ x ∂(ν : Measure M)))) :
    Tendsto μ l (𝓝 ν) := by
  refine tendsto_probabilityMeasure_of_compact_cutoffs ?_ h
  intro K U hK hU hKU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨φ, hzero, hone, hφ⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I isOpen_interior.isClosed_compl
      hK.isClosed (disjoint_left.mpr fun x hx hxK => hx (hKL hxK))
  have hsup : HasCompactSupport (φ : M → ℝ) := HasCompactSupport.intro' hL hL.isClosed
    fun x hx => hzero (fun hxi => hx (interior_subset hxi))
  exact ⟨φ, φ.contMDiff, φ.contMDiff.continuous, hsup, hone,
    fun x hx => hLU (interior_subset (not_not.mp (fun hxi => hx (hzero hxi)))), hφ⟩

end BryantBlueprint.SphericalEnd
