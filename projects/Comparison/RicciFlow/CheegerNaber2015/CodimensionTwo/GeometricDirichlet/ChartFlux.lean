import DifferentialGeometry.Analysis.Elliptic.DistributionalSupersolution
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! Smooth conductivity solutions give harmonic functions of the original metric. -/
noncomputable section
open Manifold Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Analysis Analysis.Laplacian.MetricExtension Analysis.Laplacian.ChartLocalLaplacian
  Analysis.Laplacian.TensorRegularity Analysis.Laplacian.DistributionalSupersolution
  Integral.Measure Integral.L2 Geometry.Operator Geometry.Connection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation:max "Std" e:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ e))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The native invariant Laplacian of a compactly supported smooth chart function is zero
where its actual metric conductivity is in equilibrium. -/
theorem laplacian_chartTestPullback_eq_zero_of_conductivity
    (g : SmoothRiemannianMetric I M) (a : M) (v : Std E → ℝ) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ chartTargetEuclid (I := I) a)
    (x : Std E) (hx : x ∈ chartTargetEuclid (I := I) a)
    (h : (∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
      (fun z => DeGiorgi.matMulE (Matrix.of (fun i j => weightedInvGramOnEuclid g a i j z))
        (DeGiorgi.smoothGradField v z) i) x (EuclideanSpace.single i 1)) = 0) :
    laplacian (LeviCivita g) g (chartTestPullback (I := I) a v)
      ((extChartAt I a).symm ((toEuclidean (E := E)).symm x)) = 0 := by
  have hsm := chartTestPullback_contMDiff (I := I) a hv hc hs
  rw [laplacian_levi_eq g hsm]
  have hdiv := laplacian_chart_divergence (I := I) g a hv hc hs hx
  have he (i : Fin (Module.finrank ℝ E)) :
      laplacianChartTestFlux g a v i = fun z => DeGiorgi.matMulE
        (Matrix.of (fun i j => weightedInvGramOnEuclid g a i j z))
        (DeGiorgi.smoothGradField v z) i := by
    funext z
    rfl
  simp_rw [euclidPartial_def, he] at hdiv
  rw [h] at hdiv
  exact (mul_eq_zero.mp hdiv).resolve_left (densityOnEuclid_pos g a hx).ne'

end DifferentialGeometry
