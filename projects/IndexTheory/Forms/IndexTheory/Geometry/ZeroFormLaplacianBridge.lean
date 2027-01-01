import IndexTheory.Geometry.HodgeLaplacianOneForm4
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Tensor.Exterior.ZeroForm

/-!
# The zero-form Hodge Laplacian is the scalar Laplacian

For a smooth function `u`, the Hodge Laplacian `Δ₀ = δ₁ d₀` of the zero-form `u` is
`-div grad u`, the negative of DifferentialGeometry's scalar Laplacian `laplacian (LeviCivita g) g`.
-/

noncomputable section

namespace IndexTheory


section ZeroFormLaplacianBridge
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [T2Space M] in
private theorem duSec_eq_toMultilinear_exteriorDerivative
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    duSec (I := I) u hu x =
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (exteriorDerivative (ofFunction u hu))) x := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hv, duSec_apply]
  exact (differential1FormFun_apply_eq_mvfderiv u x (v 0)).trans
    (exteriorDerivative_ofFunction_apply u hu x (v 0)).symm

/-- **`Δ₀ = -div grad`.** The zero-form Hodge Laplacian `δ₁ d₀` of a smooth function is the
negative of DifferentialGeometry's scalar Laplacian (Levi-Civita divergence of the gradient). -/
theorem toFunction_metricHodgeLaplacianZeroForm_ofFunction
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    toFunction (metricHodgeLaplacianZeroForm g o (ofFunction u hu)) x =
      -laplacian (LeviCivita g) g u x := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (LeviCivita g) ∞ :=
    leviCivita_contMDiffCovariantDerivativeLocally g
  have hmc : IsMetricCompatible (I := I) (LeviCivita g) g := by
    simpa [LeviCivita] using (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g)
  have hlap : laplacian (LeviCivita g) g u x =
      metricTraceFirstTwo0SAt g (hessianSec (I := I) (LeviCivita g) hcov u hu x) Fin.elim0 :=
    scalarLap_smooth (I := I) (LeviCivita g) hcov g hmc u hu
  have hsec : duSec (I := I) u hu =
      AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (exteriorDerivative (ofFunction u hu)) :=
    DFunLike.ext _ _ (duSec_eq_toMultilinear_exteriorDerivative u hu)
  rw [hlap, hessianSec_apply, hsec]
  change metricCodifferentialOneForm g o (exteriorDerivative (ofFunction u hu)) x
    (0 : Fin 0 → TangentSpace I x) = _
  rw [metricCodifferentialOneForm_eq_neg_trace]
  congr 2

/-- `Δ₀` on functions: the zero-form Hodge Laplacian, read as a function. -/
theorem metricHodgeLaplacianZeroForm_eq_ofFunction_neg_laplacian
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    toFunction (metricHodgeLaplacianZeroForm g o (ofFunction u hu)) =
      fun x => -laplacian (LeviCivita g) g u x :=
  funext (toFunction_metricHodgeLaplacianZeroForm_ofFunction g o u hu)

end ZeroFormLaplacianBridge



end IndexTheory
