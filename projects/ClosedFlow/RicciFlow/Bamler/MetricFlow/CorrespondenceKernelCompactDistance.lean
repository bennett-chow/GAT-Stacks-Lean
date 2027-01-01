/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCompactKernelBound
import RicciFlow.Topology.MetricSpace.VaryingCompactDistance
/-! # Full Claim 7.10.2 for actual backward rows -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- Full Claim7.10.2: all actual source rows and ALL target points satisfy the
compact-distance error bound, with its exact coefficient2. The target rows may
be the actual support-valued limits before a target flow has been constructed. -/
theorem eventually_mapped_kernel_le_edist_add_infEDist
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n) (hst : s ≤ t)
    {Y : Type w} [MetricSpace Y] (j : Y → C.Space t) (hj : Isometry j)
    (p : Y → ProbabilityMeasure (C.Space s))
    (hp : LipschitzWith 1 (fun y => WassersteinOne.ofProbabilityMeasure (p y)))
    (ha : ∀ y, ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => wassersteinOnePrimal
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩))
        (p y)) atTop (𝓝 0))
    {K : Set Y} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : (F n).Slice ⟨t, C.subset_domain n (ht n)⟩, ∀ y : Y,
      wassersteinOnePrimal
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst x).map (C.embedding n ⟨s, hs n⟩)) (p y) ≤
        edist (C.embedding n ⟨t, ht n⟩ x) (j y) + 2 * Metric.infEDist y K + ENNReal.ofReal ε := by
  let f (n : ℕ) (x : (F n).Slice ⟨t, C.subset_domain n (ht n)⟩) :
      WassersteinOne (C.Space s) := WassersteinOne.ofProbabilityMeasure
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst x).map (C.embedding n ⟨s, hs n⟩))
  have hf (n : ℕ) : LipschitzWith 1 (f n) := by
    apply LipschitzWith.of_edist_le
    intro x y
    change wassersteinOnePrimal _ _ ≤ edist x y
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ (C.isometry_embedding n ⟨s, hs n⟩)]
    exact (F n).wassersteinOnePrimal_kernel_le_edist _ _ hst x y
  apply LipschitzWith.eventually_edist_le_add_infEDist_of_varying_sources
    (fun n => C.embedding n ⟨t, ht n⟩) (fun n => C.isometry_embedding n ⟨t, ht n⟩)
    j hj f hf (fun y => WassersteinOne.ofProbabilityMeasure (p y)) hp ?_ hK hε
  intro y
  obtain ⟨xn, hx, hp⟩ := ha y
  exact ⟨xn, hx, tendsto_iff_edist_tendsto_0.mpr hp⟩
end Bamler.MetricFlow.Correspondence
