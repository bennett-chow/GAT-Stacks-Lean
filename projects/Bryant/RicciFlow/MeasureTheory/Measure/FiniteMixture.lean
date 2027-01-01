/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Weak approximation by finite mixtures of point masses

On a separable pseudo-metric space with a measurable structure containing the open sets, every
probability measure is the weak limit of a sequence of finite mixtures of point masses
`∑_{x ∈ F_j} a_j(x) δ_x` (`ProbabilityMeasure.exists_tendsto_finite_mixture`), and a kernel
applied to a finite mixture of point masses is the mixture of its rows
(`Measure.comp_finsetSum_smul_dirac`).

Lane L6c, step S4b (scout S-L6C, P-S3K's plan §5): in the proof of Claim 9.23.4(c) of Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023 (the fourth claim
environment of the proof of Lemma 9.23), the time-`T` measure of a conjugate heat flow of `X^∞`
is approximated weakly by finite mixtures of point masses, for which the claim follows from the
conjugate heat kernel case. P-S3K's plan approximates by truncation and Lemma 2.4 (finitely
supported rational measures are `W₁`-dense among measures of finite first moment). Here the
approximants are the push-forwards `μ ∘ e_j⁻¹` by Mathlib's nearest-point simple functions
`e_j = SimpleFunc.nearestPt` of a dense sequence, which converge pointwise to the identity; weak
convergence is dominated convergence. This needs no moment condition, no truncation, no
completeness and no diagonal argument, so Lemma 2.4 is not used.

## Main results

* `MeasureTheory.Measure.comp_finsetSum_smul_dirac`: `κ ∘ (∑ a_x δ_x) = ∑ a_x κ(x)`.
* `MeasureTheory.ProbabilityMeasure.exists_tendsto_finite_mixture`: S4b.
-/

open Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

namespace MeasureTheory

/-- **A kernel applied to a finite mixture of point masses** is the mixture of its rows:
`κ ∘ (∑_{x ∈ F} a_x δ_x) = ∑_{x ∈ F} a_x κ(x)`. -/
theorem Measure.comp_finsetSum_smul_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (F : Finset X) (a : X → ℝ≥0) :
    κ ∘ₘ (∑ x ∈ F, a x • Measure.dirac x) = ∑ x ∈ F, a x • κ x := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_finsetSum_measure, Measure.coe_finsetSum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' x (κ.measurable_coe hs), Measure.smul_apply]

/-- **Weak approximation by finite mixtures of point masses** (step S4b of lane L6c). On a
separable pseudo-metric space whose measurable structure contains the open sets, every
probability measure `μ` is the weak limit of probability measures `m_j` that are finite mixtures
`∑_{x ∈ F_j} a_j(x) δ_x` of point masses. The `m_j` are the push-forwards of `μ` by nearest-point
simple functions of a dense sequence (`SimpleFunc.nearestPt`), with the masses of the cells as
weights; weak convergence is dominated convergence. This replaces the truncation and Lemma 2.4 of
P-S3K's plan: no moment condition and no completeness are needed. -/
theorem ProbabilityMeasure.exists_tendsto_finite_mixture {Y : Type*} [PseudoMetricSpace Y]
    [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure Y) :
    ∃ (F : ℕ → Finset Y) (a : ℕ → Y → ℝ≥0) (m : ℕ → ProbabilityMeasure Y),
      (∀ j, ∑ x ∈ F j, a j x = 1) ∧
      (∀ j, (m j : Measure Y) = ∑ x ∈ F j, a j x • Measure.dirac x) ∧ Tendsto m atTop (𝓝 μ) := by
  classical
  have : Nonempty Y := μ.nonempty
  let f : ℕ → SimpleFunc Y Y := fun j => SimpleFunc.nearestPt (TopologicalSpace.denseSeq Y) j
  refine ⟨fun j => (f j).range, fun j y => μ ((f j) ⁻¹' {y}),
    fun j => μ.map (f j), fun j => ?_, fun j => ?_, ?_⟩
  · apply ENNReal.coe_injective
    push_cast
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    rw [SimpleFunc.sum_range_measure_preimage_singleton, measure_univ]
  · ext s hs
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (f j).measurable hs,
      Measure.coe_finsetSum, Finset.sum_apply]
    have key : ∀ y ∈ (f j).range, (μ ((f j) ⁻¹' {y}) • Measure.dirac y) s =
        if y ∈ s then (μ : Measure Y) ((f j) ⁻¹' {y}) else 0 := fun y _ => by
      rw [Measure.smul_apply, Measure.dirac_apply' y hs, ENNReal.smul_def, smul_eq_mul,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      by_cases hy : y ∈ s <;> simp [hy]
    rw [Finset.sum_congr rfl key, ← Finset.sum_filter, SimpleFunc.sum_measure_preimage_singleton]
    congr 1
    ext y
    simp
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hmap : ∀ j, ∫ y, φ y ∂((μ.map (f j) : ProbabilityMeasure Y) :
        Measure Y) = ∫ y, φ (f j y) ∂(μ : Measure Y) := fun j => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map (f j).measurable.aemeasurable φ.continuous.aestronglyMeasurable
    simp only [hmap]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun j => (φ.continuous.measurable.comp (f j).measurable).aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall fun y => φ.norm_coe_le_norm _)
      (Eventually.of_forall fun y => (φ.continuous.tendsto y).comp
        (SimpleFunc.tendsto_nearestPt ?_))
    rw [(TopologicalSpace.denseRange_denseSeq Y).closure_eq]
    exact mem_univ y

end MeasureTheory

end
