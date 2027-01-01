/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import RicciFlow.Probability.Kernel.RowMixtureConvergence
import Mathlib.Probability.Kernel.Composition.CompMap
/-! # Reproduction of limiting kernels from old terminal slices
Rowwise weak convergence passes through the fixed intermediate point-kernel
measure. The old reproduction identity and uniqueness of weak limits give the
new composition identity, including when the two limits use different tails.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Weak limits of measurably mapped old point kernels reproduce through any
fixed intervening old time. No concentration or support hypothesis is needed. -/
theorem kernel_limit_comp
    {I : Set ℝ} (F : MetricFlow.{u} I)
    {S T : I} (hST : S ≤ T) (r : ℕ → I) (hrS : ∀ n, r n ≤ S)
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Measurable (i n))
    (κS : Kernel (F.Slice S) Z) [IsMarkovKernel κS]
    (κT : Kernel (F.Slice T) Z) [IsMarkovKernel κT]
    (hS : ∀ x, Tendsto (fun n =>
      (F.kernelProbability (r n) S (hrS n) x).map (i n)) atTop
      (𝓝 (κS x).toProbabilityMeasure))
    (hT : ∀ x, Tendsto (fun n =>
      (F.kernelProbability (r n) T ((hrS n).trans hST) x).map (i n)) atTop
      (𝓝 (κT x).toProbabilityMeasure)) :
    κS ∘ₖ F.kernel S T hST = κT := by
  let K (n : ℕ) : Kernel (F.Slice S) Z := (F.kernel (r n) S (hrS n)).map (i n)
  have : ∀ n, IsMarkovKernel (K n) := fun n => Kernel.IsMarkovKernel.map _ (hi n)
  have hK (x : F.Slice S) : Tendsto (fun n => (K n x).toProbabilityMeasure) atTop
      (𝓝 (κS x).toProbabilityMeasure) := by
    have he (n : ℕ) : (K n x).toProbabilityMeasure =
        (F.kernelProbability (r n) S (hrS n) x).map (i n) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [K, Kernel.map_apply _ (hi n), Measure.coe_toProbabilityMeasure,
        ProbabilityMeasure.toMeasure_map, kernelProbability]
    simpa only [he] using hS x
  ext1 x
  have hm := Kernel.tendsto_comp_toProbabilityMeasure_of_row_tendsto hK
    (F.kernel S T hST x)
  have he (n : ℕ) : (K n ∘ₘ F.kernel S T hST x).toProbabilityMeasure =
      (F.kernelProbability (r n) T ((hrS n).trans hST) x).map (i n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map,
      kernelProbability]
    rw [← Measure.map_comp _ _ (hi n)]
    change ((F.kernel (r n) S (hrS n) ∘ₖ F.kernel S T hST) x).map (i n) = _
    rw [F.kernel_comp]
  have hlim := tendsto_nhds_unique (by simpa only [he] using hm) (hT x)
  exact congrArg (fun p : ProbabilityMeasure Z => (p : Measure Z)) hlim
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- The reproduction identity remains valid when the two old terminal times
have independently chosen admissible convergence tails. -/
theorem kernel_limit_comp_of_tails
    {I : Set ℝ} (F : MetricFlow.{u} I)
    {S T : I} (hST : S ≤ T) (r : ℕ → I)
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Measurable (i n))
    (κS : Kernel (F.Slice S) Z) [IsMarkovKernel κS]
    (κT : Kernel (F.Slice T) Z) [IsMarkovKernel κT]
    (hS : ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ S), ∀ x,
      Tendsto (fun n =>
        (F.kernelProbability (r (n + N)) S (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
        atTop (𝓝 (κS x).toProbabilityMeasure))
    (hT : ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T), ∀ x,
      Tendsto (fun n =>
        (F.kernelProbability (r (n + N)) T (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
        atTop (𝓝 (κT x).toProbabilityMeasure)) :
    κS ∘ₖ F.kernel S T hST = κT := by
  have he (U : I) (x : F.Slice U) (m n : ℕ) (hm : r m ≤ U) (hn : r n ≤ U)
      (hmn : m = n) :
      (F.kernelProbability (r m) U hm x).map (i m) =
        (F.kernelProbability (r n) U hn x).map (i n) := by
    subst n
    rfl
  obtain ⟨NS, hNS, hS⟩ := hS
  obtain ⟨NT, hNT, hT⟩ := hT
  apply F.kernel_limit_comp hST (fun n => r (n + (NS + NT)))
    (fun n => hNS _ (by omega)) (fun n => i (n + (NS + NT)))
    (fun n => hi (n + (NS + NT))) κS κT
  · intro x
    have hh := (hS x).comp (tendsto_add_atTop_nat NT)
    exact hh.congr fun n => he _ _ _ _ _ _ (by dsimp; omega)
  · intro x
    have hh := (hT x).comp (tendsto_add_atTop_nat NS)
    exact hh.congr fun n => he _ _ _ _ _ _ (by dsimp; omega)
end Bamler.MetricFlow
