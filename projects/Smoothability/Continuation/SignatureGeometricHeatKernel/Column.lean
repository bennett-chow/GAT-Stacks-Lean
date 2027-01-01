import Continuation.SignatureGeometricHeatKernel.Semigroup

/-! Point-source limits of the genuine two-form heat against fixed smooth global tests. -/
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

omit [BoundarylessManifold I M] in
theorem smooth_twoForm_inner_integral (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 2) :
    inner ℝ (smoothFormToAlternatingL2 g 2 α) (smoothFormToAlternatingL2 g 2 β) =
      ∫ y, (twoFormMetricData g y).inner (α y) (β y) ∂riemannianVolumeMeasure I M g := by
  rw [smoothFormToAlternatingL2_inner]
  change (Nat.factorial 2 : ℝ) * (∫ y, metricExteriorInnerAt g y (α y) (β y)
    ∂riemannianVolumeMeasure I M g) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y =>
    (inner0S_eq_factorial_mul_metricExteriorInnerAt g y (α y) (β y)).symm

private theorem tendsto_of_metric_pairing {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (d : MetricFiberData V) {l : Filter J} {f : J → V} {v : V}
    (h : ∀ w, Tendsto (fun j => d.inner w (f j)) l (𝓝 (d.inner w v))) : Tendsto f l (𝓝 v) := by
  let b := Module.finBasis ℝ V
  have hc (i) : Tendsto (fun j => b.repr (f j) i) l (𝓝 (b.repr v i)) := by
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using h (d.flat.symm (b.coord i))
  have hp := tendsto_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ V))) fun i _ =>
    (hc i).smul (tendsto_const_nhds (x := b i))
  simpa only [b.sum_repr] using hp

/-- A family of smooth columns converging on fixed smooth tests to a point mass evolves
at every fixed positive time to the actual heat kernel column between the given fibers. -/
theorem tendsto_twoFormHeat_of_point_mass (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x y : M) (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (P : ℝ → DifferentialForm I M 2)
    (hmass : ∀ β : DifferentialForm I M 2,
      Tendsto (fun ε => ∫ z, (twoFormMetricData g z).inner (β z) (P ε z)
        ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 ((twoFormMetricData g y).inner (β y) v)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => (smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 (P ε))) x)
      (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x y v)) := by
  apply tendsto_of_metric_pairing (twoFormMetricData g x)
  intro w
  obtain ⟨β, hβ, hcol⟩ := exists_smooth_heat_adjoint_column g o t ht x w
  have htest (ε : ℝ) :
      (twoFormMetricData g x).inner w
          ((smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 (P ε))) x) =
        ∫ z, (twoFormMetricData g z).inner (β z) (P ε z) ∂riemannianVolumeMeasure I M g := by
    rw [← smooth_twoForm_inner_integral, hβ, twoFormHeatEvaluationAdjoint_inner,
      twoFormHeatEvaluation_apply]
  have he : (twoFormMetricData g y).inner (β y) v =
      (twoFormMetricData g x).inner w (twoFormHeatKernel g o t ht x y v) := by
    rw [hcol, twoFormHeatKernel_inner, (twoFormMetricData g x).inner_comm,
      twoFormHeatKernel_inner, real_inner_comm]
  simpa only [htest, ← he] using hmass β

end IndexTheory.Analysis
