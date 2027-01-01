/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Topology.MetricSpace.LipschitzProduct

/-! Compact cutoff products of intrinsic Lipschitz functions. -/
noncomputable section
open Set
open scoped NNReal ENNReal


open Bundle Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Multiplying an arbitrary intrinsic Lipschitz function by a smooth compact
cutoff produces a compact intrinsic Lipschitz function. -/
theorem exists_intrinsic_lipschitz_compact_mul
    (g : SmoothRiemannianMetric I M) {χ f : M → ℝ} {L : ℝ≥0}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    ∃ C : ℝ≥0, (∀ x y, edist (χ x * f x) (χ y * f y) ≤
      (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      HasCompactSupport (fun x => χ x * f x) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : RegularSpace M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hfL : LipschitzWith L f := hf
  obtain ⟨K, _, hK⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (hχ.of_le (by simp)) hχc
  obtain ⟨A, hA⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨B, hB⟩ := hχc.exists_bound_of_continuousOn hfL.continuous.continuousOn
  let A' : ℝ≥0 := ⟨max A 0, le_max_right _ _⟩
  let B' : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hp := lipschitzWith_mul_of_support_bound
    (A := A') (B := B') (show LipschitzWith K χ from hK) hfL
    (fun x => (hA x).trans (le_max_left _ _))
    (fun x hx => (hB x hx).trans (le_max_left _ _))
  exact ⟨B' * K + A' * L, hp, hχc.mul_right⟩
end DifferentialGeometry
