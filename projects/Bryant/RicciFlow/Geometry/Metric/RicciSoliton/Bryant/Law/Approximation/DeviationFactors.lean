/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DriftProduct
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RicciDeviation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawCorrection

/-! # Scalar curvature and the potential differential in the deviation equation

The zero-tensor representing scalar curvature and the one-tensor representing the
potential differential are genuine sections for the same rough Laplacian. Their
equations and first derivatives determine the reaction terms for Brendle's tensor.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.CheegerGromovCompactness

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E₄) (H := E₄) (I := I₄) (M := M) ∞

open NormalEndChart in
/-- The derivative of the rank-zero curvature tensor is the metric dual of the
gradient of scalar curvature. -/
theorem metricNabla_scalarCurvatureTensor (g : SmoothRiemannianMetric I₄ M) :
    metricNabla0S g (scalarCurvatureTensor g) =
      metricDualOneForm g (gradG g ⟨metricScalarAt g, metricScalar_smooth g⟩) := by
  apply DFunLike.ext _ _ fun x => tensor0SSpace_ext (I := I₄) 1 x ?_
  intro vs
  have h : vs = fun _ => vs 0 := by funext i; fin_cases i; rfl
  rw [h, metricDualOneForm_apply]
  change iterCov g 0 (scalarCurvatureTensor g) 1 x (fun _ => vs 0) =
    g.inner x (gradFun g (metricScalarAt g) x) (vs 0)
  rw [scalarCurvatureTensor_covStep_apply, inner_gradFun, mvfderiv_real_eq_mfderiv]
  rfl

open NormalEndChart in
/-- The rank-zero curvature tensor satisfies the soliton scalar curvature equation
under the tensor rough Laplacian, with its full norm-squared Ricci reaction. -/
theorem SteadySolitonEquations.weightedRough_scalarCurvatureTensor
    (hs : SteadySolitonEquations g f) (x : M) (vs : Fin 0 → TangentSpace I₄ x) :
    weightedRoughLaplacian0S g (-f) (scalarCurvatureTensor g) x vs =
      -2 * normSq0S g x 2 (metricRicciAt g x) := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let P := gradFun g (-f) x
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have h₂ (i) : metricNabla0S g (metricDualOneForm g (gradG g R)) x
      (metricTraceInput (I := I₄) (e i) (e i) vs) = hessFun g R x (e i) (e i) := by
    have ht : metricTraceInput (I := I₄) (e i) (e i) vs = vec2 (I := I₄) (e i) (e i) := by
      funext k; fin_cases k <;> rfl
    rw [ht, metricNabla_metricDualOneForm, hessFun_eq_cov_grad g R.contMDiff]
    rfl
  have h₁ : metricDualOneForm g (gradG g R) x (Fin.cons P vs) =
      g.inner x P (gradFun g R x) := by
    have ht : Fin.cons P vs = fun _ => P := by funext k; fin_cases k; rfl
    rw [ht, metricDualOneForm_apply]
    exact g.symm x _ _
  have hscalar := gradientRicciSoliton_weightedLaplacian_scalar hs.soliton x
  change weightedLaplacian g (-f) R x = _ at hscalar
  rw [weightedLaplacian_apply] at hscalar
  erw [← laplacian_levi_eq g R.contMDiff x,
    laplacian_eq_sum_hessFun g R R.contMDiff x e he, zero_mul, zero_sub] at hscalar
  rw [weightedRoughLaplacian0S_frame g (-f) _ x e he, metricNabla_scalarCurvatureTensor]
  change (∑ i, metricNabla0S g (metricDualOneForm g (gradG g R)) x
      (metricTraceInput (I := I₄) (e i) (e i) vs)) - _ = _
  simp_rw [h₂]
  erw [h₁]
  change (∑ i, hessFun g R x (e i) (e i)) - g.inner x P (gradFun g R x) = _ at hscalar ⊢
  linarith only [hscalar]

/-- The covariant derivative of the potential one-form is the actual Ricci tensor. -/
theorem SteadySolitonEquations.metricNabla_potentialDual (hs : SteadySolitonEquations g f)
    (x : M) (v w : TangentSpace I₄ x) :
    metricNabla0S g (metricDualOneForm g (gradG g f)) x (Fin.cons v (fun _ : Fin 1 => w)) =
      ricciTensor g x v w := by
  have ht : Fin.cons v (fun _ : Fin 1 => w) = vec2 (I := I₄) v w := by
    funext i; fin_cases i <;> rfl
  rw [ht, metricNabla_metricDualOneForm, ← hessian_outward_potential g f hs.soliton,
    hessFun_eq_cov_grad g f.contMDiff]
  rfl

/-- The potential one-form is weighted harmonic for the rough Laplacian. -/
theorem SteadySolitonEquations.weightedRough_potentialDual (hs : SteadySolitonEquations g f)
    (x : M) (v : TangentSpace I₄ x) :
    weightedRoughLaplacian0S g (-f) (metricDualOneForm g (gradG g f)) x (fun _ => v) = 0 := by
  rw [weightedRoughLaplacian_metricDualOneForm]
  have h := weightedVectorLaplacian_gradient_eq_zero g (-f) f hs.soliton hs.weighted_potential x
  change weightedVectorLaplacian g (-f) (gradG g f) x = 0 at h
  rw [h, map_zero]
  rfl

end BryantBlueprint
