/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantGreen
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Tensor.Alternating.Section

/-!
# The formal adjoint from one-forms to functions

The exterior derivative on zero-forms is the covariant derivative of the
underlying rank-zero tensor. The covariant Green formula therefore identifies
its formal adjoint with minus divergence.
-/

noncomputable section
open Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tensor0Iso_eval (x : M) (A : Tensor0SSpace 0 I x) :
    tensor0Iso I M x A = A (0 : Fin 0 → TangentSpace I x) := by
  change A _ = A _
  congr 1

/-- On zero-forms, the actual exterior derivative equals the covariant
derivative of the associated tensor. -/
theorem exteriorDerivative_zeroForm_tensor (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) (exteriorDerivative (ofFunction f hf)) =
    metricNabla0S g (AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) (ofFunction f hf)) := by
  let T : Tensor0SField (I := I) (M := M) ∞ 0 :=
    AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) (ofFunction f hf)
  have hs : scalarFn I M T = f := by
    funext x
    rw [scalarFn_apply, tensor0Iso_eval]
    rfl
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro z
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x (z 0)
  have hz : z = Fin.cons (X x) (0 : Fin 0 → TangentSpace I x) := by
    funext i
    fin_cases i
    exact hX.symm
  have hn := totalNabla0SFun_apply_section 0 (LeviCivita g) X T x
    (0 : Fin 0 → TangentSpace I x)
  rw [nabla0SFun_eq_tensor0SCovariantDerivative,
    tensor0SCovariantDerivative_apply_zero, hs] at hn
  have he : ((tensor0Iso I M x).symm (mvfderiv (I := I) f x (X x)))
      (0 : Fin 0 → TangentSpace I x) = mvfderiv (I := I) f x (X x) := by
    rw [← tensor0Iso_eval, ContinuousLinearEquiv.apply_symm_apply]
  rw [he] at hn
  change exteriorDerivative (ofFunction f hf) x z = metricNabla0S g T x z
  rw [hz]
  have hc : Fin.cons (X x) (0 : Fin 0 → TangentSpace I x) = fun _ : Fin 1 => X x := by
    funext i
    fin_cases i
    rfl
  rw [hc]
  calc
    _ = mvfderiv (I := I) f x (X x) := exteriorDerivative_ofFunction_apply f hf x (X x)
    _ = _ := by
      rw [hc] at hn
      exact hn.symm

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The formal-adjoint identity for exterior differentiation of functions
on a closed manifold, using the canonical tensor representations. -/
theorem integral_exteriorDerivative_zeroForm_pairing [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (alpha : DifferentialForm I M 1) :
    let F : Tensor0SField (I := I) (M := M) ∞ 0 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) (ofFunction f hf)
    let A : Tensor0SField (I := I) (M := M) ∞ 1 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) alpha
    (∫ x, inner0S g x 1
      (AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _))
          (exteriorDerivative (ofFunction f hf)) x) (A x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      -(∫ x, inner0S g x 0 (F x) (covDiv0SField g A x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro F A
  rw [exteriorDerivative_zeroForm_tensor g]
  exact integral_metricNabla_eq_neg_covDiv g F A

end RicciFlow.Geometry.Hodge
