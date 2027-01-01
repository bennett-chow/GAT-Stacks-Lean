import IndexTheory.Index.MetricPontryaginForm
import IndexTheory.Index.SpinCurvature4
import DifferentialGeometry.Geometry.Curvature.MetricPairing
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

/-!
Original Levi-Civita curvature supplies the skew and pair-symmetry premises of
Pro's finite spin-curvature trace identity. This does not yet identify the
curvature of the actual spinor connection with its finite representation.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open IndexTheory.Index IndexTheory.Index.Spin4 IndexTheory.Index.TwoFormRepresentation4
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.SpinCIndex.ProCurvatureMatrixConsumer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] [T2Space M]

/-- The actual metric curvature two-form matrix is skew in its frame indices. -/
theorem original_metric_curvature_skew
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x))
    (i j : Fin 4) :
    metricCurvatureTwoFormMatrixAt g b j i = -metricCurvatureTwoFormMatrixAt g b i j := by
  ext v
  simp only [metricCurvatureTwoFormMatrixAt, metricCurvatureTwoFormAt_apply,
    ContinuousAlternatingMap.neg_apply, metricRm04StandardAt_apply, metricRm04At_inner]
  have h := riemannOp_metric_skew g x (v 0) (v 1) (b i) (b j)
  rw [g.symm x (b i)] at h
  change g.inner x (riemannOp (LeviCivita g) x (v 0) (v 1) (b i)) (b j) =
    -g.inner x (riemannOp (LeviCivita g) x (v 0) (v 1) (b j)) (b i)
  linarith only [h]

/-- Pair symmetry is proved for the original tangent curvature entries. -/
theorem original_metric_curvature_pair_symmetry
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) :
    (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, curvatureCoordinates, TwoFormWedge4.coordinates,
    metricCurvatureTwoFormMatrixAt, metricCurvatureTwoFormAt_apply,
    metricRm04StandardAt_apply, metricRm04At_inner]
  change g.inner x
    (riemannOp (LeviCivita g) x (b (pairFirst p)) (b (pairSecond p)) (b (pairSecond q)))
    (b (pairFirst q)) = g.inner x
      (riemannOp (LeviCivita g) x (b (pairFirst q)) (b (pairSecond q)) (b (pairSecond p)))
      (b (pairFirst p))
  rw [riemannOp_inner_pair_symm g x, riemannOp_swap]
  simp only [map_neg, neg_apply]
  have h := riemannOp_metric_skew g x (b (pairFirst q)) (b (pairSecond q))
    (b (pairFirst p)) (b (pairSecond p))
  rw [g.symm x (b (pairFirst p))] at h
  linarith only [h]

/-- Instantiate the published finite contraction with actual Levi-Civita forms.
The determinant-curvature entries F are still an explicit intermediate input. -/
theorem original_metric_spin_curvature_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x))
    (F : SpinMatrix) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      supertrace (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        F i j * spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        F i j)) =
      ((∑ i : Fin 4, ∑ j : Fin 4,
        ContinuousAlternatingMap.wedgeProduct (metricCurvatureTwoFormMatrixAt g b i j)
          (metricCurvatureTwoFormMatrixAt g b j i) (ContinuousLinearMap.mul ℝ ℝ) b : ℝ) : ℂ) :=
  sum_supertrace_spinCurvatureOrdered_form _
    (original_metric_curvature_skew g x b) b (original_metric_curvature_pair_symmetry g x b) F

/-- In an actual orthonormal frame, the finite spin-curvature contraction is
normalized by the SAME smooth metric Pontryagin form. Actual spinor-curvature
representation and oriented spin-frame matching remain separate producers. -/
theorem original_metric_spin_curvature_trace_eq_pontryagin
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (F : SpinMatrix) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      supertrace (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        F i j * spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        F i j)) =
      ((-(8 * Real.pi ^ 2) * metricPontryaginFourForm g x b : ℝ) : ℂ) := by
  have hp : metricPontryaginFourForm g x b = -(1 / (8 * Real.pi ^ 2)) *
      (∑ i : Fin 4, ∑ j : Fin 4,
        ContinuousAlternatingMap.wedgeProduct (metricCurvatureTwoFormMatrixAt g b i j)
          (metricCurvatureTwoFormMatrixAt g b j i) (ContinuousLinearMap.mul ℝ ℝ) b) := by
    simpa using congrArg
      (fun T : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x [⋀^Fin 4]→L[ℝ] ℝ => T b)
      (metricPontryaginFourForm_eq_curvaturePolynomial g b hb)
  rw [original_metric_spin_curvature_trace]
  apply congrArg Complex.ofReal
  rw [hp]
  field_simp [Real.pi_ne_zero]

#check @original_metric_curvature_skew
#check @original_metric_curvature_pair_symmetry
#check @original_metric_spin_curvature_trace
#check @original_metric_spin_curvature_trace_eq_pontryagin
#print axioms original_metric_curvature_skew
#print axioms original_metric_curvature_pair_symmetry
#print axioms original_metric_spin_curvature_trace
#print axioms original_metric_spin_curvature_trace_eq_pontryagin

end IndexTheory.SpinCIndex.ProCurvatureMatrixConsumer
