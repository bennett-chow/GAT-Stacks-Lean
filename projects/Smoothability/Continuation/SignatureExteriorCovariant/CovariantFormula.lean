import Continuation.SignatureMetricTraceDerivative.All
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import Continuation.SignatureExteriorCovariant.ExteriorComparison

/-! Alternation of the original covariant derivative gives the original exterior derivative. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- At a point of zero torsion, exterior differentiation of a positive-degree form
alternates its original total covariant derivative. -/
theorem exteriorDerivative_apply_eq_totalNabla {n : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M (n + 1)) (x : M) (ht : cov.torsion x = 0)
    (v : Fin (n + 2) → TangentSpace I x) :
    exteriorDerivative α x v = ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
      totalNabla0SFun (n + 1) cov (AlternatingSection.toMultilinearSection α) x
        (Fin.cons (v i) (i.removeNth v)) := by
  let A : Tensor0SField ∞ (n + 1) (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection α
  change exteriorDerivative α x v = ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
    totalNabla0SFun (n + 1) cov A x (Fin.cons (v i) (i.removeNth v))
  choose V hVx hVcov using fun i => TensorLieDeriv.exists_cov_zero_at cov x (v i)
  have hbr (i j : Fin (n + 2)) : VectorField.mlieBracket I (fun y => V i y)
      (fun y => V j y) x = 0 := by
    have h := cov.torsion_apply (x := x) (V i).mdifferentiableAt (V j).mdifferentiableAt
    rw [ht, hVcov, hVcov] at h
    simpa only [_root_.zero_apply, sub_self, zero_sub, neg_eq_zero] using h.symm
  have hzero (i j : Fin (n + 2)) (w : Fin n → TangentSpace I x) :
      α x (Matrix.vecCons (VectorField.mlieBracket I (fun y => V i y) (fun y => V j y) x) w) = 0 :=
    (α x).map_coord_zero 0 (by rw [hbr]; rfl)
  have h := TauCeti.mextDeriv_apply_vectorField (φ := fun y => α y)
    (V := fun i y => V i y) (x := x) α.mdifferentiableAt (fun i => (V i).mdifferentiableAt)
  rw [← exteriorDerivative_eq_mextDeriv α x] at h
  simp only [hzero, smul_zero, Finset.sum_const_zero, sub_zero, hVx] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have hi := mvfderiv_tensor0SField_eval_of_cov_zero cov
    A (i.removeNth V) x
    (fun a => hVcov (i.succAbove a)) (v i)
  change mvfderiv I (fun y => α y (fun a => V (i.succAbove a) y)) x (v i) = _ at hi
  simp only [Fin.removeNth, hVx] at hi
  change (-1 : ℤ) ^ (i : ℕ) •
    mvfderiv I (fun y => α y (fun a => V (i.succAbove a) y)) x (v i) = _
  rw [hi]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- The original metric connection gives the invariant exterior-derivative formula,
with no supplied torsion or compatibility premise. -/
theorem exteriorDerivative_apply_eq_metricNabla {n : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M (n + 1)) (x : M)
    (v : Fin (n + 2) → TangentSpace I x) :
    exteriorDerivative α x v = ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x
        (Fin.cons (v i) (i.removeNth v)) := by
  apply exteriorDerivative_apply_eq_totalNabla (metricCov g) α x
  exact congrFun (Geometry.Connection.LeviCivita_torsion_eq_zero g) x

end DifferentialGeometry.DifferentialForm
