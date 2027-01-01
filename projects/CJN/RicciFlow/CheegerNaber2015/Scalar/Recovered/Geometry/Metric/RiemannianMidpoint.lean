/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Geodesic.Ray
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Actual complete Riemannian midpoints for local center changes. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A complete connected smooth Riemannian manifold has an actual midpoint,
including when the two endpoints coincide. -/
theorem exists_riemannian_midpoint
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o x : M) :
    ∃ y : M, (riemannianEDistOf g o y).toReal = (riemannianEDistOf g o x).toReal / 2 ∧
      (riemannianEDistOf g y x).toReal = (riemannianEDistOf g o x).toReal / 2 := by
  let d := (riemannianEDistOf g o x).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  obtain ⟨γ, hzero, hend, _, hdist⟩ :=
    exists_distance_parametrized_minimizer_of_complete g hg o x
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd⟩
  have hhalf : d / 2 ∈ Icc 0 d := ⟨by positivity, by linarith⟩
  have hdmem : d ∈ Icc 0 d := ⟨hd, le_rfl⟩
  refine ⟨γ (d / 2), ?_, ?_⟩
  · have hh := hdist 0 h0 (d / 2) hhalf
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ d / 2)] at hh
    rw [hh, ENNReal.toReal_ofReal (by positivity : 0 ≤ d / 2)]
  · have hh := hdist (d / 2) hhalf d hdmem
    rw [hend, abs_of_nonpos (by linarith : d / 2 - d ≤ 0)] at hh
    rw [hh, ENNReal.toReal_ofReal (by linarith : 0 ≤ -(d / 2 - d))]
    dsimp only [d]
    ring
end DifferentialGeometry
