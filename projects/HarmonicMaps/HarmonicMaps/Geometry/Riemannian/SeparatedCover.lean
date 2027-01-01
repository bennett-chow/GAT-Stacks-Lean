/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.SeparatedCover
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Finite separated covers in the original Riemannian extended distance

Compactness of a containing set gives total boundedness in the actual
metric-compatible uniformity. Centers stay in the subset being covered,
which need not be closed. No connectedness or global completeness is
required.
-/

noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M]

/-- Every subset of a compact set has a finite positive-radius separated net
for the original Riemannian distance, with all centers in that same subset.
The compactness premise is a geometric input, not a conclusion inferred from
the existence of an unrelated complete extension of the metric. -/
theorem exists_finset_separated_riemannian_cover_of_isCompact
    (g : SmoothRiemannianMetric I M) {A K : Set M}
    (hK : IsCompact K) (hAK : A ⊆ K) {r : ℝ} (hr : 0 < r) :
    ∃ J : Finset M,
      (∀ a ∈ J, a ∈ A) ∧
      (∀ a ∈ J, ∀ b ∈ J, a ≠ b → ENNReal.ofReal r < riemannianEDistOf g a b) ∧
      (∀ x ∈ A, ∃ a ∈ J, riemannianEDistOf g x a ≤ ENNReal.ofReal r) := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : (x : M) → NormedAddCommGroup (TangentSpace I x) := fun x =>
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : (x : M) → InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    InnerProductSpace.ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : 0 < ε := hr
  have he : (ε : ℝ≥0∞) = ENNReal.ofReal r := by
    change (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ)
    simp only [ENNReal.ofReal_coe_nnreal]
  have hA : TotallyBounded A := hK.totallyBounded.subset hAK
  obtain ⟨C, hCA, hC, hsep, hcover⟩ :=
    Metric.exists_finite_separated_cover_of_totallyBounded hε hA
  refine ⟨hC.toFinset, ?_, ?_, ?_⟩
  · intro a ha
    exact hCA (hC.mem_toFinset.mp ha)
  · intro a ha b hb hab
    have hd := hsep (hC.mem_toFinset.mp ha) (hC.mem_toFinset.mp hb) hab
    change (ε : ℝ≥0∞) < riemannianEDistOf g a b at hd
    rwa [he] at hd
  · intro x hx
    obtain ⟨a, ha, hd⟩ := hcover hx
    refine ⟨a, hC.mem_toFinset.mpr ha, ?_⟩
    change riemannianEDistOf g x a ≤ (ε : ℝ≥0∞) at hd
    rwa [he] at hd

end DifferentialGeometry.Geometry.Riemannian

end
