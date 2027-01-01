/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapDensityAllTimes
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples

/-!
# Non-vacuity of the ingredients of S5 in dimension `0`

Examples for `LimitMapDensityAllTimes` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, proof of Lemma 9.23, Claim 9.23.8(a)) on the `0`-dimensional
realization `pointRealization` of `Lemma923MapRealizationExamples`, its limit maps
(`pointRealization_exists_limitMap`) and an extension of them (`LimitMap.exists_kernelExtension`).

- `pointRealization_exists_forall_mem_range_map`: the uniform form of Claim 9.23.7(a) with
  `S = φ_{∞,t₀}(M')`.
- `pointRealization_exists_forall_abs_integral_kernel_sub_le`: the uniform estimate for the heat
  flow of every continuous chart test function.

`M'` is a point, so every continuous function on it has compact support and every subset of a
slice image is compact: the hypotheses are jointly satisfiable. The examples do not exercise the
chart geometry. An example of S5 itself would need the identity `φ_{∞,t}^* μ_t = v_t dg'_t` at the
times of `Q` for a conjugate heat flow `μ` of the point flow, which is the dimension-`0`
computation of Claim 9.23.8 (scout S-L6C, `L6cDim0.lean`); it is not repeated here.
-/

open Set Filter MeasureTheory Topology MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- **The uniform form of Claim 9.23.7(a) for `pointRealization`**: there are limit maps and an
extension `X` of them such that, at every time `t₀` of the window, a point of `X^∞_t`, `t - t₀`
small, whose kernel at `t₀` is `W₁`-close to a Dirac mass on `φ_{∞,t₀}(M')` lies in
`φ_{∞,t}(M')`. -/
theorem pointRealization_exists_forall_mem_range_map :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∀ t₀ (h₀ : t₀ ∈ Ioo pointRealization.lo pointRealization.hi),
        ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
          ∀ t (ht : t ∈ Ioo pointRealization.lo pointRealization.hi) (h : t₀ ≤ t), t - t₀ < δ →
            ∀ x : pointPair.flow.Slice ⟨t, pointRealization.times_none ht⟩,
              ∀ z ∈ range (X.map t₀ h₀),
                wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
                  (pointPair.flow.kernelProbability ⟨t₀, pointRealization.times_none h₀⟩
                    ⟨t, pointRealization.times_none ht⟩ h x) < ENNReal.ofReal η →
                  x ∈ range (X.map t ht) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, fun t₀ h₀ => X.exists_forall_mem_range_map_of_wassersteinOnePrimal_lt h₀
    (Set.subsingleton_range _).isCompact subset_rfl⟩

/-- **The uniform heat-flow estimate for `pointRealization`**: there are limit maps and an
extension `X` of them such that, for every time `t₀` of the window, every continuous `f` on `M'`
and every `ε > 0`, the heat flow of `f ∘ φ_{∞,t₀}⁻¹` (extended by zero) is `ε`-close on `X^∞_t` to
`f ∘ φ_{∞,t}⁻¹` (extended by zero) for `t ↘ t₀`. -/
theorem pointRealization_exists_forall_abs_integral_kernel_sub_le :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∀ t₀ (h₀ : t₀ ∈ Ioo pointRealization.lo pointRealization.hi)
        (f : pointRealization.spaceOpens → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ t (ht : t ∈ Ioo pointRealization.lo pointRealization.hi) (h : t₀ ≤ t), t - t₀ < δ →
            ∀ x : pointPair.flow.Slice ⟨t, pointRealization.times_none ht⟩,
              |∫ z, Function.extend
                    (fun p : pointRealization.spaceOpens => X.map t₀ h₀ ⟨p.1, p.2⟩) f 0 z
                  ∂pointPair.flow.kernel ⟨t₀, pointRealization.times_none h₀⟩
                    ⟨t, pointRealization.times_none ht⟩ h x -
                Function.extend (fun p : pointRealization.spaceOpens => X.map t ht ⟨p.1, p.2⟩)
                  f 0 x| ≤ ε := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, fun t₀ h₀ f hf ε hε => X.exists_forall_abs_integral_kernel_sub_le h₀ hf
    (Set.subsingleton_of_subsingleton.isCompact) hε⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
