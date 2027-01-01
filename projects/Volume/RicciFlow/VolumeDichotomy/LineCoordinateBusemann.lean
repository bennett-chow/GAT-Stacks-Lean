/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.MetricProductBusemann
import DifferentialGeometry.Geometry.Comparison.Busemann.Line.Parallel

/-! # Intrinsic identification of the actual product line coordinate -/
noncomputable section
open Bundle Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual coordinate is minus the genuine Busemann function whenever
its actual distance to the translated ray has the product Pythagorean law. -/
theorem busemann_eq_neg_of_line_coordinate_pythagorean
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} {p : M} {γ : ℝ → M}
    (hγ : IsMinimizingRay g p γ) (b : M → ℝ)
    (hpyth : ∀ x, ∃ A : ℝ, ∀ n : ℕ,
      ((riemannianEDist I (γ (n:ℝ)) x).toReal) ^ 2 =
        A ^ 2 + ((n:ℝ)-b x) ^ 2) :
    ∀ x, busemann (I := I) γ x = -b x := by
  intro x
  obtain ⟨A,hA⟩ := hpyth x
  have hlim := tendsto_distance_sub_nat_of_pythagorean
    (fun n : ℕ => (riemannianEDist I (γ (n:ℝ)) x).toReal) A (b x)
    (fun _ => ENNReal.toReal_nonneg) hA
  exact tendsto_nhds_unique (tendsto_busemannApprox hγ x) hlim
end RicciFlow.VolumeDichotomy
