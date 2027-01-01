import IndexTheory.Geometry.AngularBoundaryTensorCoordinates4
import IndexTheory.Geometry.AngularBoundaryExpression4

/-! # A finite coordinate expression for the constructed Chern boundary form

All coordinate tensors use one fixed basis. The inverse Gram matrix and square
root determinant are explicit; the curvature coefficients are those of the
actual covariant Riemann tensor, in the same basis.
-/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

namespace IndexTheory.AngularForm

attribute [local instance] Classical.propDecidable
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def coordinateTensorEvaluation (b : Basis (Fin 4) ℝ E)
    (R : (Fin 4 → Fin 4) → ℝ) (v : Fin 4 → E) : ℝ :=
  ∑ s : Fin 4 → Fin 4, (∏ i, b.repr (v i) (s i)) * R s

private theorem coordinateTensorEvaluation_eq (b : Basis (Fin 4) ℝ E)
    (R : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (v : Fin 4 → E) :
    coordinateTensorEvaluation b (fun s => R (fun i => b (s i))) v = R v := by
  classical
  have hv : v = fun i => ∑ j, b.repr (v i) j • b j :=
    funext fun i => (b.sum_repr (v i)).symm
  calc
    coordinateTensorEvaluation b (fun s => R (fun i => b (s i))) v =
        ∑ s : Fin 4 → Fin 4, R (fun i => b.repr (v i) (s i) • b (s i)) := by
      simp only [coordinateTensorEvaluation, R.map_smul_univ, smul_eq_mul]
    _ = R (fun i => ∑ j, b.repr (v i) j • b j) := by
      exact (R.toMultilinearMap.map_sum (fun i j => b.repr (v i) j • b j)).symm
    _ = R v := congrArg R hv.symm

private def coordinateVolume (b : Basis (Fin 4) ℝ E)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → E) : ℝ :=
  Real.sqrt A.det * b.det v

private def coordinateVolumeCurvature (b : Basis (Fin 4) ℝ E)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (R : (Fin 4 → Fin 4) → ℝ) (v : Fin 4 → E) : ℝ :=
  ∑ j, ∑ k, A⁻¹ j k *
    (∑ a, ∑ d, A⁻¹ a d *
      (coordinateVolume b A ![v 0,v 1,b a,b j] *
        coordinateTensorEvaluation b R ![v 2,v 3,b k,b d]))

/-- Finite fixed-basis expression of the angular form with the basis's positive
orientation. The signed formula for any actual orientation is proved below. -/
def boundaryCoordinateExpression (b : Basis (Fin 4) ℝ E)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (R : (Fin 4 → Fin 4) → ℝ)
    (u : E) (theta projection : Fin 3 → E) : ℝ :=
  (1 / (12 * Real.pi ^ 2)) * (6 * coordinateVolume b A (Matrix.vecCons u theta)) +
    (1 / (8 * Real.pi ^ 2)) *
      (coordinateVolumeCurvature b A R ![u,theta 0,projection 1,projection 2] +
       coordinateVolumeCurvature b A R ![u,theta 1,projection 2,projection 0] +
       coordinateVolumeCurvature b A R ![u,theta 2,projection 0,projection 1])

private theorem continuous_coordinateTensorEvaluation {T : Type*} [TopologicalSpace T]
    (b : Basis (Fin 4) ℝ E) (R : T → (Fin 4 → Fin 4) → ℝ)
    (v : T → Fin 4 → E) (hR : Continuous R) (hv : Continuous v) :
    Continuous (fun t => coordinateTensorEvaluation b (R t) (v t)) := by
  have hc (i j : Fin 4) : Continuous (fun t => b.repr (v t i) j) :=
    (continuous_apply j).comp (b.continuous_coe_repr.comp ((continuous_apply i).comp hv))
  unfold coordinateTensorEvaluation
  fun_prop

private theorem continuous_coordinateVolume {T : Type*} [TopologicalSpace T]
    (b : Basis (Fin 4) ℝ E) (A : T → Matrix (Fin 4) (Fin 4) ℝ)
    (v : T → Fin 4 → E) (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun t => coordinateVolume b (A t) (v t)) :=
  (Real.continuous_sqrt.comp hA.matrix_det).mul (b.continuous_toMatrix.matrix_det.comp hv)

private theorem continuous_coordinateVolumeCurvature {T : Type*} [TopologicalSpace T]
    (b : Basis (Fin 4) ℝ E) (A : T → Matrix (Fin 4) (Fin 4) ℝ)
    (R : T → (Fin 4 → Fin 4) → ℝ) (v : T → Fin 4 → E)
    (hA : Continuous A) (hdet : ∀ t, (A t).det ≠ 0)
    (hR : Continuous R) (hv : Continuous v) :
    Continuous (fun t => coordinateVolumeCurvature b (A t) (R t) (v t)) := by
  have hi : Continuous (fun t => (A t)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply (continuousAt_matrix_inv (A t) ?_).comp hA.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet t)
  have hvol (a j : Fin 4) := continuous_coordinateVolume b A
    (fun t => ![v t 0,v t 1,b a,b j]) hA (by fun_prop)
  have hcurv (k d : Fin 4) := continuous_coordinateTensorEvaluation b R
    (fun t => ![v t 2,v t 3,b k,b d]) hR (by fun_prop)
  unfold coordinateVolumeCurvature
  fun_prop

/-- Joint continuity of the finite angular expression wherever the Gram matrix
is nonsingular. No convergence or continuity of an angular form is assumed. -/
theorem continuous_boundaryCoordinateExpression {T : Type*} [TopologicalSpace T]
    (b : Basis (Fin 4) ℝ E) (A : T → Matrix (Fin 4) (Fin 4) ℝ)
    (R : T → (Fin 4 → Fin 4) → ℝ) (u : T → E)
    (theta projection : T → Fin 3 → E) (hA : Continuous A)
    (hdet : ∀ t, (A t).det ≠ 0) (hR : Continuous R) (hu : Continuous u)
    (htheta : Continuous theta) (hp : Continuous projection) :
    Continuous (fun t => boundaryCoordinateExpression b (A t) (R t)
      (u t) (theta t) (projection t)) := by
  have hvol := continuous_coordinateVolume b A
    (fun t => Matrix.vecCons (u t) (theta t)) hA (by fun_prop)
  have hc (i j k : Fin 3) := continuous_coordinateVolumeCurvature b A R
    (fun t => ![u t,theta t i,projection t j,projection t k]) hA hdet hR (by fun_prop)
  unfold boundaryCoordinateExpression
  exact (continuous_const.mul (continuous_const.mul hvol)).add
    (continuous_const.mul (((hc 0 1 2).add (hc 1 2 0)).add (hc 2 0 1)))

variable [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The constructed angular expression is the finite coordinate function of the
actual Gram matrix and actual curvature coefficients. The only orientation
factor is the sign of the chosen fixed basis. -/
theorem boundaryExpression_eq_boundaryCoordinateExpression
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (u : TangentSpace I x) (theta projection : Fin 3 → TangentSpace I x) :
    boundaryExpression (metricVolumeFormAt g o x) (volumeCurvatureTensor g o x)
      u theta projection =
    (if b.orientation = o.orientation x then (1 : ℝ) else -1) *
      boundaryCoordinateExpression b (Matrix.of (fun i j => g.inner x (b i) (b j)))
        (fun s => metricRm04At g x (fun i => b (s i))) u theta projection := by
  classical
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j => g.inner x (b i) (b j))
  let R := fun s : Fin 4 → Fin 4 => metricRm04At g x (fun i => b (s i))
  let sign : ℝ := if b.orientation = o.orientation x then 1 else -1
  have hvol (v : Fin 4 → TangentSpace I x) :
      metricVolumeFormAt g o x v = sign * coordinateVolume b A v := by
    rw [metricVolumeFormAt_apply_eq_signed_sqrt_det_mul_det g o x b]
    dsimp only [coordinateVolume,A,sign]
    ring
  have hcurv (v : Fin 4 → TangentSpace I x) :
      volumeCurvatureTensor g o x v = sign * coordinateVolumeCurvature b A R v := by
    rw [volumeCurvatureTensor_apply_matrix_inv g o x b]
    dsimp only [coordinateVolumeCurvature,R,A]
    simp only [hvol,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    have heq : vec4 (v 2) (v 3) (b k) (b d) = ![v 2,v 3,b k,b d] := by
      funext i; fin_cases i <;> rfl
    rw [heq]
    erw [coordinateTensorEvaluation_eq b (metricRm04At g x)]
    dsimp only [A]
    ring_nf
    rfl
  change boundaryExpression (metricVolumeFormAt g o x) (volumeCurvatureTensor g o x)
    u theta projection = sign * boundaryCoordinateExpression b A R u theta projection
  unfold boundaryExpression boundaryCoordinateExpression
  erw [hvol,hcurv,hcurv,hcurv]
  ring

end IndexTheory.AngularForm
