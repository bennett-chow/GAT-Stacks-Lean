/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.Codifferential
import RicciFlow.Geometry.Hodge.OneForm
import DifferentialGeometry.Geometry.Connection.LeviCivita.Divergence.FrameInvariance

/-!
# Agreement of the all-degree codifferential with minus divergence

Metric compatibility identifies the induced connection on one-forms with the
metric dual of the tangent connection. Consequently the actual all-degree
codifferential specializes exactly to the already verified one-form operator.
-/

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Bundle

namespace DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- Metric compatibility identifies the actual one-form connection with the
metric dual of the tangent connection. -/
theorem alternating_one_apply_eq_inner_covariant_sharp
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : IsMetricCompatible cov g) (α : DifferentialForm I M 1)
    (x : M) (X v : TangentSpace I x) :
    cov.alternating 1 α x X (fun _ => v) =
      g.inner x (cov (sharpOneForm g α) x X) v := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  rw [← hY]
  rw [CovariantDerivative.alternating_apply_of_mdifferentiableAt cov 1
    (fun _ y => Y y) α.mdifferentiableAt (fun _ => Y.mdifferentiableAt)]
  have hpair : (fun y => α y (fun _ : Fin 1 => Y y)) =
      (fun y => g.inner y (sharpOneForm g α y) (Y y)) :=
    funext fun y => (inner_sharpOneForm g α y (Y y)).symm
  rw [hpair, hcov.mvfderiv_inner X (sharpOneForm g α).mdifferentiableAt Y.mdifferentiableAt]
  rw [Fin.sum_univ_one]
  have heval : α x (Function.update (fun _ : Fin 1 => Y x) 0 (cov Y x X)) =
      g.inner x (sharpOneForm g α x) (cov Y x X) := by
    have hargs : Function.update (fun _ : Fin 1 => Y x) 0 (cov Y x X) =
        fun _ : Fin 1 => cov Y x X := by
      ext i
      fin_cases i
      rfl
    rw [hargs]
    exact (inner_sharpOneForm g α x (cov Y x X)).symm
  rw [heval]
  exact add_sub_cancel_right _ _

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The all-degree geometric codifferential has the expected degree-one value. -/
theorem toFunction_codifferential_one [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) :
    toFunction (codifferential g α) x =
      -Integral.DivergenceTheorem.divergenceG g (sharpOneForm g α) x := by
  classical
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hd := codifferential_apply_orthonormal g α e he
  have hdv := congrArg (fun a : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ => a 0) hd
  have htrace := metricTracePair0SAt_eq_sum_basis g e _
    (metricInverseInBasis_of_orthonormal g e he) (nablaCovTensor g (sharpOneForm g α) x)
  rw [metricTracePair0SAt_nablaCov_eq_divergence] at htrace
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    nablaCovTensor_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at htrace
  change (codifferential g α x) 0 = _
  rw [hdv, htrace]
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ((leviCivitaConnectionOfMetric g).alternating 1 α x (e i))
      (Fin.cons (e i) 0) = _
  have hargs : (Fin.cons (e i) 0 : Fin 1 → TangentSpace I x) = fun _ => e i := by
    ext j
    fin_cases j
    rfl
  rw [hargs]
  exact alternating_one_apply_eq_inner_covariant_sharp g _
    (leviCivitaConnectionOfMetric_isMetricCompatible g) α x (e i) (e i)

/-- The two constructions agree as actual smooth zero-forms. -/
theorem codifferential_eq_codifferentialOneForm [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    codifferential g α = codifferentialOneForm g α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv]
  exact (toFunction_codifferential_one g α x).trans
    (congrFun (toFunction_codifferentialOneForm g α) x).symm

end DifferentialGeometry.DifferentialForm
