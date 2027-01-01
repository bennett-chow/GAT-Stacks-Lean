import IndexTheory.Index.MetricPontryaginForm
import IndexTheory.Index.MetricSignatureCurvature4
import IndexTheory.Index.TwoFormWedge4

/-!
# The genuine metric four-form in signature curvature coordinates

The global smooth metric Pontryagin form is evaluated in an orthonormal frame
and compared with the six-dimensional curvature calculation. Its one-third
multiple is a geometric local density; no integral signature theorem or heat
kernel expansion is asserted here.
-/

noncomputable section

namespace IndexTheory.Index

open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry.Curvature
open CurvatureCoordinates4 TwoFormRepresentation4 SignatureCurvature4
open MetricSignatureCurvature4
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Skewness comes from the genuine metric Riemann tensor. -/
theorem metricCurvatureTwoFormMatrixAt_skew (g : SmoothRiemannianMetric I M)
    {x : M} (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (i j : Fin 4) :
    metricCurvatureTwoFormMatrixAt g e j i = -metricCurvatureTwoFormMatrixAt g e i j := by
  ext v
  exact (metricRm_isAlgCurvForm g x).anti_last (v 0) (v 1) (e i) (e j)

/-- The metric curvature two-form coordinates equal the actual signature
curvature matrix entries, with the column convention fixed. -/
theorem metricCurvatureTwoFormMatrixAt_coordinates (g : SmoothRiemannianMetric I M)
    {x : M} (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (p q : Fin 6) :
    TwoFormWedge4.coordinates
      (metricCurvatureTwoFormMatrixAt g e (pairFirst p) (pairSecond p)) e q =
      matrix (coefficients g x e) p q := by
  rw [matrix_coefficients]
  change metricRm04StandardAt g x (e (pairFirst q)) (e (pairSecond q))
    (e (pairSecond p)) (e (pairFirst p)) = _
  rw [(metricRm_isAlgCurvForm g x).pair_swap, (metricRm_isAlgCurvForm g x).anti_first]

/-- The curvature-coefficient wedge trace equals minus twice the chiral
coefficient polynomial. In an orthonormal basis this is the metric curvature
trace and the difference of the two Weyl operator norms, as used below. -/
theorem metricCurvatureTraceWedge_apply (g : SmoothRiemannianMetric I M)
    {x : M} (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ContinuousAlternatingMap.wedgeProduct
        (metricCurvatureTwoFormMatrixAt g e i j) (metricCurvatureTwoFormMatrixAt g e j i)
        (ContinuousLinearMap.mul ℝ ℝ) e) = -2 * deltaW (coefficients g x e) := by
  rw [TwoFormWedge4.trace_wedge_eq_neg_two _ (metricCurvatureTwoFormMatrixAt_skew g e)]
  rw [deltaW_eq_wedge_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [TwoFormWedge4.wedge_apply_eq_wedgeTop]
  have hsymm (a : Fin 6) : matrix (coefficients g x e) p a =
      matrix (coefficients g x e) a p := by
    rw [matrix_coefficients, matrix_coefficients]
    congr 1
    exact (metricRm_isAlgCurvForm g x).pair_swap _ _ _ _
  congr 1 <;> funext a <;> rw [metricCurvatureTwoFormMatrixAt_coordinates, hsymm]

/-- The genuine metric Pontryagin density in an orthonormal four-frame. -/
theorem metricPontryaginFourForm_apply (g : SmoothRiemannianMetric I M)
    {x : M} (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    metricPontryaginFourForm g x e = deltaW (coefficients g x e) / (4 * Real.pi ^ 2) := by
  rw [metricPontryaginFourForm_eq_curvaturePolynomial g e horth]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  rw [metricCurvatureTraceWedge_apply]
  ring

/-- The degree-four metric L-density on the actual manifold. -/
def metricSignatureDensityForm4 (g : SmoothRiemannianMetric I M) : DifferentialForm I M 4 :=
  (1 / 3 : ℝ) • metricPontryaginFourForm g

/-- Evaluating the metric L-density gives the normalized local signature
polynomial. To write this as a density times dV the frame is positively oriented. -/
theorem metricSignatureDensityForm4_apply (g : SmoothRiemannianMetric I M)
    {x : M} (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    metricSignatureDensityForm4 g x e = deltaW (coefficients g x e) / (12 * Real.pi ^ 2) := by
  change (1 / 3 : ℝ) * metricPontryaginFourForm g x e = _
  rw [metricPontryaginFourForm_apply g e horth]
  ring

end IndexTheory.Index
