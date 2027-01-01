import IndexTheory.Connection.CodifferentialCovariant
import IndexTheory.Connection.CodifferentialThreeFormCovariant
import IndexTheory.Tensor.MetricTraceOrthonormal
import IndexTheory.Connection.ExteriorDerivativeSecondCovariant
import DifferentialGeometry.Geometry.Operator.CovariantTensor

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem metricNabla_form_apply {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k)
    (x : M) (X : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X v) =
      (LeviCivita g).alternating k (fun y => α y) x X v :=
  totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x X v

variable [I.Boundaryless]

private theorem codifferentialTwo_tensor_field
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricCodifferentialTwoForm g o α) =
      (-1 : ℝ) • metricTraceFirstTwoField g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) := by
  apply DFunLike.ext _ _
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  change metricCodifferentialTwoForm g o α x v =
    (-1 : ℝ) * (metricTraceFirstTwoField g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α)) x v)
  rw [neg_one_mul, hv, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  exact metricCodifferentialTwoForm_eq_neg_trace g o α x (v 0)

/-- The covariant derivative of the two-form codifferential is the negative
contraction of its canonical second covariant derivative. -/
theorem metricCodifferentialTwoForm_covariantDerivative_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X v : TangentSpace I x) :
    (LeviCivita g).alternating 1 (fun y => metricCodifferentialTwoForm g o α y)
        x X ![v] =
      -∑ i, metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) x ![X, b i, b i, v] := by
  rw [← metricNabla_form_apply g (metricCodifferentialTwoForm g o α) x X ![v],
    codifferentialTwo_tensor_field, metricNabla0S_smul]
  change (-1 : ℝ) * (totalNabla0SFun 1 (LeviCivita g)
    (metricTraceFirstTwoField g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))) x ![X, v]) = _
  rw [neg_one_mul]
  congr 1
  exact nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hON X ![v]

/-- The Hodge Laplacian of a two-form is the negative trace of its second
covariant derivative plus the two contracted covariant commutators. -/
theorem metricHodgeLaplacianTwoForm_covariant_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricHodgeLaplacianTwoForm g o α x ![u, v] =
      let A := metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α));
      -(∑ i, A x ![b i, b i, u, v]) +
        ∑ i, ((A x ![b i, u, b i, v] - A x ![u, b i, b i, v]) -
          (A x ![b i, v, b i, u] - A x ![v, b i, b i, u])) := by
  rw [metricHodgeLaplacianTwoForm_apply]
  change DifferentialForm.exteriorDerivative (metricCodifferentialTwoForm g o α) x ![u, v] +
    metricCodifferentialThreeForm g o (DifferentialForm.exteriorDerivative α) x ![u, v] = _
  rw [DifferentialForm.exteriorDerivative_one_eq_leviCivita g,
    metricCodifferentialThreeForm_apply_orthonormal g o _ x b hON]
  simp_rw [metricCodifferentialTwoForm_covariantDerivative_apply_orthonormal g o α x b hON,
    DifferentialForm.exteriorDerivative_two_covariantDerivative g α]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end IndexTheory
