import IndexTheory.Geometry.CompactChernGaussBonnet
import IndexTheory.Integration.EulerCurvatureIntegral
import IndexTheory.Topology.BoundaryFrontierHomeomorph
import IndexTheory.Skeleton.Targets
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

/-! # Chern–Gauss–Bonnet for closed oriented four-manifolds -/
noncomputable section
open Set Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

private def wholeManifoldAtlas : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (univ : Set M) := by
  classical
  have hcharts (x : (univ : Set M)) :=
    Topology.exists_positiveChart_of_mem_open (n := 4) isOpen_univ x.property
  choose φ hφ hsub hpos using hcharts
  exact ⟨φ,hφ,fun x y hy => iff_of_true (mem_univ y) (hpos x y hy).le⟩

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On an oriented compact smooth four-manifold without boundary, the actual
Euler density integrates to the independently defined rational-homology Euler
characteristic. Finiteness of this homology is a conclusion. Empty and
disconnected manifolds are allowed. -/
theorem chernGaussBonnet_closed
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
      (∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure (𝓡 4) M g) =
        (Homology.eulerChar ℚ (TopCat.of M) : ℝ) := by
  let C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (univ : Set M) := wholeManifoldAtlas
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace (univ : Set M) := isCompact_iff_compactSpace.mp isCompact_univ
  let _ : IsEmpty (BoundaryManifold (𝓡∂ 4) (univ : Set M)) := ⟨fun x => by
    have hx := (C.boundaryFrontierHomeomorph isClosed_univ x).property
    simp only [frontier_univ,mem_empty_iff_false] at hx⟩
  obtain ⟨hfin,hχ⟩ := chernGaussBonnet_compact_domain C isCompact_univ g o
  refine ⟨(Homology.finiteHomologyType_iff_of_homeomorph ℚ
    (X := TopCat.of (univ : Set M)) (Y := TopCat.of M) (Homeomorph.Set.univ M)).mp hfin,?_⟩
  have he := Homology.eulerChar_eq_of_homeomorph ℚ
    (X := TopCat.of (univ : Set M)) (Y := TopCat.of M) (Homeomorph.Set.univ M)
  rw [he] at hχ
  simpa only [integralTopForm,integral_of_isEmpty,add_zero,integralTopFormOn,
    EulerForm.topFormDensity_four,Measure.restrict_univ] using hχ.symm

/-- The closed formula in full-tensor curvature coordinates has coefficient
1/(32π²). The norm of Riemann curvature sums all four tensor indices. -/
theorem chernGaussBonnet_closed_curvature
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    (∫ x : M, riemannNormSq g x - 4 * ricciNormSq g x +
      DifferentialGeometry.Geometry.Curvature.metricScalarAt g x ^ 2
      ∂riemannianVolumeMeasure (𝓡 4) M g) / (32 * Real.pi ^ 2) =
        (Homology.eulerChar ℚ (TopCat.of M) : ℝ) := by
  simpa only [metricEulerDensity4,eulerDensity4,eulerPolynomial4,integral_div] using
    (chernGaussBonnet_closed g o).2

/-- The full closed-manifold contract: finite rational homology, integrability
of the actual three curvature terms, and the Chern–Gauss–Bonnet equality. -/
theorem closed_theorem_goal : Skeleton.ClosedTheoremGoal (M := M) := by
  intro o g
  obtain ⟨hfin,hχ⟩ := chernGaussBonnet_closed g o
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨hfin,?_,hχ⟩
  refine ⟨?_,?_,?_⟩
  · exact integrableOn_univ.mp (integrableOn_riemannNormSq_of_isCompact g isCompact_univ)
  · exact integrableOn_univ.mp (integrableOn_ricciNormSq_of_isCompact g isCompact_univ)
  · exact integrableOn_univ.mp (integrableOn_metricScalar_sq_of_isCompact g isCompact_univ)

end IndexTheory
