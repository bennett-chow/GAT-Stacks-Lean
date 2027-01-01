/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.VaryingCompactBound
import RicciFlow.Bamler.MetricFlow.CorrespondenceCost
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.Space
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
/-! # Uniform compact-terminal bounds for actual backward rows -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u1 v1 w1
variable {ι : Type w1} {I : ι → Set ℝ} {F : ∀ n, MetricFlow.{u1} (I n)} {A : Set ℝ}
/-- Actual terminal point and backward-row transport approximations give an
eventual uniform bound on each compact terminal limit set: backward cost is
at most terminal ambient distance plus epsilon, for ALL old terminal points.
No finite moment or regularity of the approximation selections is assumed. -/
theorem eventually_kernelTransportCost_le_edist_add_on_compact
    (C : Correspondence.{u1, v1} F A) (φ : ℕ → ι) (j : ι) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (φ n)) (ht : ∀ n, (t : ℝ) ∈ C.times (φ n))
    (hsj : (s : ℝ) ∈ C.times j) (htj : (t : ℝ) ∈ C.times j) (hst : s ≤ t)
    (ha : ∀ y : (F j).Slice ⟨t, C.subset_domain j htj⟩,
      ∃ xn : ∀ n, (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩,
      Tendsto (fun n => C.embedding (φ n) ⟨t, ht n⟩ (xn n)) atTop
        (𝓝 (C.embedding j ⟨t, htj⟩ y)) ∧
      Tendsto (fun n => C.kernelTransportCost (φ n) j
        ⟨s, hs n, hsj⟩ ⟨t, ht n, htj⟩ hst (xn n, y)) atTop (𝓝 0))
    {K : Set ((F j).Slice ⟨t, C.subset_domain j htj⟩)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩,
      ∀ y ∈ K, C.kernelTransportCost (φ n) j ⟨s, hs n, hsj⟩ ⟨t, ht n, htj⟩ hst (x, y) ≤
        edist (C.embedding (φ n) ⟨t, ht n⟩ x) (C.embedding j ⟨t, htj⟩ y) + ENNReal.ofReal ε := by
  let f (n : ℕ) (x : (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩) :
      WassersteinOne (C.Space s) := WassersteinOne.ofProbabilityMeasure
        (((F (φ n)).kernelProbability ⟨s, C.subset_domain (φ n) (hs n)⟩
          ⟨t, C.subset_domain (φ n) (ht n)⟩ hst x).map (C.embedding (φ n) ⟨s, hs n⟩))
  let g (y : (F j).Slice ⟨t, C.subset_domain j htj⟩) : WassersteinOne (C.Space s) :=
    WassersteinOne.ofProbabilityMeasure (((F j).kernelProbability
      ⟨s, C.subset_domain j hsj⟩ ⟨t, C.subset_domain j htj⟩ hst y).map
        (C.embedding j ⟨s, hsj⟩))
  have hf (n : ℕ) : LipschitzWith 1 (f n) := by
    apply LipschitzWith.of_edist_le
    intro x y
    change wassersteinOnePrimal _ _ ≤ edist x y
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ (C.isometry_embedding (φ n) ⟨s, hs n⟩)]
    exact (F (φ n)).wassersteinOnePrimal_kernel_le_edist _ _ hst x y
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_edist_le
    intro x y
    change wassersteinOnePrimal _ _ ≤ edist x y
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ (C.isometry_embedding j ⟨s, hsj⟩)]
    exact (F j).wassersteinOnePrimal_kernel_le_edist _ _ hst x y
  apply LipschitzWith.eventually_edist_le_add_on_compact_of_varying_sources
    (fun n => C.embedding (φ n) ⟨t, ht n⟩) (fun n => C.isometry_embedding (φ n) ⟨t, ht n⟩)
    (C.embedding j ⟨t, htj⟩) (C.isometry_embedding j ⟨t, htj⟩) f hf g hg ?_ hK hε
  intro y
  obtain ⟨xn, hp, hk⟩ := ha y
  exact ⟨xn, hp, tendsto_iff_edist_tendsto_0.mpr hk⟩
end Bamler.MetricFlow.Correspondence
