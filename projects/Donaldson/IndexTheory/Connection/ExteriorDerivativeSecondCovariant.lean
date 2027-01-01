import IndexTheory.Connection.ExteriorDerivativeCovariant
import IndexTheory.Connection.AlternatingCovariantDerivative
import DifferentialGeometry.Geometry.Operator.CovariantTensor

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.DifferentialForm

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

private theorem metricNabla_domDomCongr_apply {s s' : ℕ}
    (g : SmoothRiemannianMetric I M) (e : Fin s ≃ Fin s')
    (T : Tensor0SField (I := I) (M := M) (n := ∞) s)
    (x : M) (X : TangentSpace I x) (v : Fin s' → TangentSpace I x) :
    metricNabla0S g (Tensor0SField.domDomCongr ∞ e T) x (Fin.cons X v) =
      metricNabla0S g T x (Fin.cons X (v ∘ e)) := by
  change totalNabla0SFun s' (metricCov g) (Tensor0SField.domDomCongr ∞ e T)
    x (Fin.cons X v) = _
  rw [totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  simp only [cons_apply_frontExtendEquiv]
  rfl

variable [I.Boundaryless]

private theorem exteriorDerivative_two_tensor_field
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (exteriorDerivative α) =
      let A := metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α)
      A - Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 3) 1) A +
        Tensor0SField.domDomCongr ∞
          ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) A := by
  dsimp only
  apply DFunLike.ext _ _
  intro x
  apply ContinuousMultilinearMap.ext
  intro slots
  have hslots : slots = ![slots 0, slots 1, slots 2] := by
    funext i
    fin_cases i <;> rfl
  have hswap : slots ∘ Equiv.swap (0 : Fin 3) 1 = ![slots 1, slots 0, slots 2] := by
    funext i
    fin_cases i <;> rfl
  have hcycle : slots ∘ ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) =
      ![slots 2, slots 0, slots 1] := by
    funext i
    fin_cases i <;> rfl
  change exteriorDerivative α x slots =
    metricNabla0S g (AlternatingSection.toMultilinearSection α) x slots -
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x
        (slots ∘ Equiv.swap (0 : Fin 3) 1) +
      metricNabla0S g (AlternatingSection.toMultilinearSection α) x
        (slots ∘ ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)))
  rw [hswap, hcycle, hslots, exteriorDerivative_two_eq_leviCivita g]
  erw [metricNabla_form_apply, metricNabla_form_apply, metricNabla_form_apply]
  rfl

omit [I.Boundaryless] in
private theorem metricNabla_alternating_three_apply
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 3)
    (x : M) (X u v w : TangentSpace I x) :
    metricNabla0S g (A - Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 3) 1) A +
      Tensor0SField.domDomCongr ∞
        ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) A) x ![X, u, v, w] =
      metricNabla0S g A x ![X, u, v, w] - metricNabla0S g A x ![X, v, u, w] +
        metricNabla0S g A x ![X, w, u, v] := by
  rw [metricNabla0S_add, metricNabla0S_sub]
  change metricNabla0S g A x ![X, u, v, w] -
    metricNabla0S g (Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 3) 1) A)
      x ![X, u, v, w] +
    metricNabla0S g (Tensor0SField.domDomCongr ∞
      ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) A) x ![X, u, v, w] = _
  erw [metricNabla_domDomCongr_apply g (Equiv.swap (0 : Fin 3) 1) A x X ![u, v, w],
    metricNabla_domDomCongr_apply g
      ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) A x X ![u, v, w]]
  have hswap : ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 = ![v, u, w] := by
    funext i
    fin_cases i <;> rfl
  have hcycle : ![u, v, w] ∘ ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) =
      ![w, u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [hswap, hcycle]
  rfl

/-- Differentiating the exterior derivative of a smooth two-form alternates
its canonical second covariant derivative in the three form slots. -/
theorem exteriorDerivative_two_covariantDerivative
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    (x : M) (X u v w : TangentSpace I x) :
    (LeviCivita g).alternating 3 (fun y => exteriorDerivative α y) x X ![u, v, w] =
      let A := metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α))
      A x ![X, u, v, w] - A x ![X, v, u, w] + A x ![X, w, u, v] := by
  rw [← metricNabla_form_apply g (exteriorDerivative α) x X ![u, v, w],
    exteriorDerivative_two_tensor_field]
  exact metricNabla_alternating_three_apply g _ x X u v w

end DifferentialGeometry.DifferentialForm
