import Continuation.SignatureExteriorCovariant.SecondDerivative

/-! One-form and two-form instances on the original metric derivative. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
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

theorem exteriorDerivative_one_eq_metricNabla (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) (u v : TangentSpace I x) :
    exteriorDerivative α x ![u, v] =
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x ![u, v] -
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x ![v, u] := by
  have h := exteriorDerivative_apply_eq_metricNabla g α x ![u, v]
  have hv : Fin.cons v ((1 : Fin 2).removeNth ![u, v]) = ![v, u] := by
    funext a
    fin_cases a <;> rfl
  simpa [Fin.sum_univ_succ, hv, sub_eq_add_neg] using h

theorem exteriorDerivative_two_eq_metricNabla (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) (x : M) (u v w : TangentSpace I x) :
    exteriorDerivative α x ![u, v, w] =
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x ![u, v, w] -
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x ![v, u, w] +
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x ![w, u, v] := by
  have h := exteriorDerivative_apply_eq_metricNabla g α x ![u, v, w]
  have hv : Fin.cons v ((1 : Fin 3).removeNth ![u, v, w]) = ![v, u, w] := by
    funext a
    fin_cases a <;> rfl
  have hw : Fin.cons w ((2 : Fin 3).removeNth ![u, v, w]) = ![w, u, v] := by
    funext a
    fin_cases a <;> rfl
  simpa [Fin.sum_univ_succ, hv, hw, sub_eq_add_neg, add_assoc] using h

/-- The differentiated two-form formula on the original bundled metric derivative. -/
theorem metricNabla0S_exteriorDerivative_two (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) (x : M) (X u v w : TangentSpace I x) :
    metricNabla0S g (AlternatingSection.toMultilinearSection (exteriorDerivative α)) x
        ![X, u, v, w] =
      let A := metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection α))
      A x ![X, u, v, w] - A x ![X, v, u, w] + A x ![X, w, u, v] := by
  have h := metricNabla0S_exteriorDerivative g α x X ![u, v, w]
  have hv : Fin.cons v ((1 : Fin 3).removeNth ![u, v, w]) = ![v, u, w] := by
    funext a
    fin_cases a <;> rfl
  have hw : Fin.cons w ((2 : Fin 3).removeNth ![u, v, w]) = ![w, u, v] := by
    funext a
    fin_cases a <;> rfl
  simpa [Fin.sum_univ_succ, hv, hw, sub_eq_add_neg, add_assoc] using h

end DifferentialGeometry.DifferentialForm
