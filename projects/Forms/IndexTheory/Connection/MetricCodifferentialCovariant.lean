import IndexTheory.Geometry.MetricCodifferential
import IndexTheory.Tensor.MetricTraceOrthonormal

/-! # The covariant derivative of the metric codifferential -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- Metric parallelism lets the covariant derivative pass through the
codifferential contraction, in every degree. -/
theorem metricCodifferential_covariantDerivative_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    (LeviCivita g).alternating k (fun y => metricCodifferential g k α y) x X v =
      -∑ i, metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) v))) := by
  rw [← totalNabla0SFun_toMultilinearSection_apply (LeviCivita g)
    (metricCodifferential g k α) x X v]
  change metricNabla0S g
    (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricCodifferential g k α)) x (Fin.cons X v) = _
  rw [metricCodifferential_toMultilinearSection, metricNabla0S_smul]
  change (-1 : ℝ) * (totalNabla0SFun k (LeviCivita g)
    (metricTraceFirstTwoField g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))) x (Fin.cons X v)) = _
  rw [neg_one_mul]
  congr 1
  exact nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hON X v

end IndexTheory
