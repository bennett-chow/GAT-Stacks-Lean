/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The finite-regularity Euclidean Laplacian

The actual Levi-Civita Laplacian agrees with the Euclidean second-derivative
trace for C2 functions. No smoothness of all orders or dimension restriction
is imposed. The proof uses the actual model-space connection and duality.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

namespace DifferentialGeometry.Geometry.Operator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
private theorem euclidean_covariant_apply
    (X : (y : V) → TangentSpace 𝓘(ℝ, V) y) {x : V}
    (hX : MDifferentiableAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V))
      (T% X) x) (v : V) :
    (LeviCivita (euclideanMetric (E := V))).toFun X x v = fderiv ℝ X x v := by
  have hx : x ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, V)) x := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ]
  have hrepr : chartESectionRepr (I := 𝓘(ℝ, V)) x X = X := by
    funext y
    rw [chartE_section_repr_eq_trivToE]
    simp only [trivToE, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [LeviCivita_chart_apply _ x hx hX, chartLeviCivita_apply _ x X hx,
    correction_eq_contr, chartChristoffelContraction_euclideanMetric, add_zero, hrepr]
  simp only [trivFromE, trivToE, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
private theorem euclidean_gradient (f : V → ℝ) :
    gradientFun (euclideanMetric (E := V)) f = gradient f := by
  funext x
  change (show V from gradientFun (euclideanMetric (E := V)) f x) = gradient f x
  apply ext_inner_right ℝ
  intro v
  calc
    inner ℝ (gradientFun (euclideanMetric (E := V)) f x) v =
        mvfderiv 𝓘(ℝ, V) f x v := by
          simpa only [euclideanMetric_inner] using!
            inner_gradientFun (euclideanMetric (E := V)) f x v
    _ = fderiv ℝ f x v := by
      rw [mvfderiv_eq_fderiv]
      rfl
    _ = inner ℝ (gradient f x) v := (inner_gradient_left (f := f) (x := x) (y := v)).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic Euclidean Levi-Civita Laplacian equals the standard Euclidean
Laplacian under exactly finite C2 regularity. -/
theorem laplacian_euclideanMetric_of_contDiff_two {f : V → ℝ}
    (hf : ContDiff ℝ 2 f) (x : V) :
    laplacian (LeviCivita (euclideanMetric (E := V))) euclideanMetric f x =
      Laplacian.laplacian f x := by
  classical
  have hgrad : MDifferentiableAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V))
      (T% (gradientFun (euclideanMetric (E := V)) f)) x :=
    (gradientFun_contMDiffAt_one euclideanMetric hf.contMDiff.contMDiffAt).mdifferentiableAt
      (by decide)
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.contDiffAt.fderiv_right (by decide)
  have hderiv : DifferentiableAt ℝ (fderiv ℝ f) x := hfd.differentiableAt (by decide)
  let A : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgradient : fderiv ℝ (gradient f) x = A.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact (A.hasFDerivAt.comp x hderiv.hasFDerivAt).fderiv
  unfold laplacian divergence
  change LinearMap.trace ℝ V
    (show V →ₗ[ℝ] V from
      ((LeviCivita (euclideanMetric (E := V))).toFun (gradientFun euclideanMetric f) x).toLinearMap)
      = Laplacian.laplacian f x
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ ((stdOrthonormalBasis ℝ V) i)
    ((LeviCivita (euclideanMetric (E := V))).toFun
      (gradientFun euclideanMetric f) x ((stdOrthonormalBasis ℝ V) i)) = _
  rw [euclidean_covariant_apply _ hgrad, euclidean_gradient, hgradient,
    ContinuousLinearMap.comp_apply, real_inner_comm, iteratedFDeriv_two_apply]
  simp only [A, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, toDual_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]

end DifferentialGeometry.Geometry.Operator
