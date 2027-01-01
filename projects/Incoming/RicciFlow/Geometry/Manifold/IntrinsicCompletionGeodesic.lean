/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.ApproximateSegments
import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Metric segments in the actual compact intrinsic completion

Approximate completed endpoints by original points. Native near-minimizing C1
paths and their variation bound give approximate interval segments. Pointwise
compactness in the original metric completion gives an exact metric segment.
-/

noncomputable section
open Set Filter Manifold UniformSpace Bundle
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every pair of completed points has an endpoint-fitted exact metric segment
when the actual original intrinsic completion is compact. -/
theorem exists_metric_segment_intrinsic_completion (g : SmoothRiemannianMetric I M) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    CompactSpace (Completion M) → ∀ p q : Completion M,
      ∃ F : Icc (0 : ℝ) 1 → Completion M, Continuous F ∧
        F ⟨0, by norm_num⟩ = p ∧ F ⟨1, by norm_num⟩ = q ∧
        ∀ s t, dist (F s) (F t) = dist p q * dist s t := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  dsimp only
  intro hcompact p q
  let := hcompact
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have happrox (z : Completion M) (n : ℕ) :
      ∃ x : M, dist (x : Completion M) z < δ n := by
    obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt z (hδ n)
    exact ⟨x, by simpa only [dist_comm] using hx⟩
  choose a ha using happrox p
  choose b hb using happrox q
  have hconv (z : Completion M) (x : ℕ → M)
      (hx : ∀ n, dist (x n : Completion M) z < δ n) :
      Tendsto (fun n => (x n : Completion M)) atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hx n).le) hδlim
  have halim := hconv p a ha
  have hblim := hconv q b hb
  have hex (n : ℕ) : ∃ f : Icc (0 : ℝ) 1 → M,
      f ⟨0, by norm_num⟩ = a n ∧ f ⟨1, by norm_num⟩ = b n ∧
      ∀ s t, |dist (f s) (f t) - dist (a n) (b n) * dist s t| ≤ δ n := by
    have hr : riemannianEDist I (a n) (b n) <
        ENNReal.ofReal (dist (a n) (b n) + δ n) := by
      change edist (a n) (b n) < _
      rw [edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [hδ n])
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
    have hvar : eVariationOn γ (Icc (0 : ℝ) 1) ≤
        ENNReal.ofReal (dist (γ 0) (γ 1) + δ n) := by
      rw [hγ0, hγ1]
      exact (Geometry.riemannianCurveVariation_le_pathELength g hγ).trans hlen.le
    obtain ⟨f, hf0, hf1, hf⟩ :=
      Metric.exists_approximate_interval_segment_of_variation γ hγ.continuousOn (hδ n).le hvar
    exact ⟨f, hf0.trans hγ0, hf1.trans hγ1, by simpa only [hγ0, hγ1] using hf⟩
  choose f hf0 hf1 hdist using hex
  apply Metric.exists_metric_segment_of_compact_approximate_segments
    (fun n s => (f n s : Completion M)) hδlim
  · simpa only [Completion.dist_eq] using halim.dist hblim
  · simpa only [hf0] using halim
  · simpa only [hf1] using hblim
  · intro n s t
    simpa only [Completion.dist_eq] using hdist n s t

end DifferentialGeometry
