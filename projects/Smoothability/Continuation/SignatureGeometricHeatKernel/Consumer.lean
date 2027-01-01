import Continuation.SignatureGeometricHeatKernel.All

/-! The diagonal heat pairing is the integrated squared metric length of its half-time column. -/
noncomputable section
open Bundle MeasureTheory Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace Topology
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite


example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (t : ℝ) (ht : 0 < t) (x : M) (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x x v) v =
      ∫ y, (twoFormMetricData g y).inner (twoFormHeatKernel g o (t / 2) (half_pos ht) y x v)
        (twoFormHeatKernel g o (t / 2) (half_pos ht) y x v) ∂riemannianVolumeMeasure I M g := by
  obtain ⟨β, hβ, hv⟩ := exists_smooth_heat_adjoint_column g o (t / 2) (half_pos ht) x v
  rw [twoFormHeatKernel_inner, ← hβ, smooth_twoForm_inner_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    congrArg₂ (twoFormMetricData g y).inner (hv y) (hv y))

end IndexTheory.Analysis
