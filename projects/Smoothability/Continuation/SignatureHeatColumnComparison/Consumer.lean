import Continuation.SignatureHeatColumnComparison.All

/-! Uniform decay of the diagonal error on the entire unit disk of the geometric fibers. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x


example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g p).inner a a ≤ 1 → ∀ (t : ℝ) (ht : 0 < t), t < δ →
      let z := twoFormHeatKernel g o t ht p p a - ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
        ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p
      (twoFormMetricData g p).inner z z < ε ^ 2 := by
  obtain ⟨A, hA, h⟩ := exists_uniform_diagonal_unit_column_bound g o
  have hpos : 0 < A + 1 := by linarith
  refine ⟨min 1 (ε / (A + 1)), lt_min zero_lt_one (div_pos hε hpos), ?_⟩
  intro p a ha t ht hδ
  have hsmall := (lt_div_iff₀ hpos).mp (hδ.trans_le (min_le_right _ _))
  have hAt : A * t < ε := by nlinarith
  exact (h p a ha t ht (hδ.trans_le (min_le_left _ _))).trans_lt
    ((sq_lt_sq₀ (mul_nonneg hA ht.le) hε.le).mpr hAt)

end IndexTheory.Analysis
