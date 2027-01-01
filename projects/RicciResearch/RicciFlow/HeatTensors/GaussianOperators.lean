/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.Gaussian
import RicciFlow.Geometry.Operator.PositiveWeightedLaplacian
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace

/-! # Differential operators for the Euclidean Gaussian normalization -/

noncomputable section
open Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry InnerProductSpace
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace RicciFlow.HeatTensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The affine transport potential as a smooth function on Euclidean space. -/
def gaussianPotentialSmooth (x v : E) : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ :=
  ⟨gaussianPotential x v,
    ((innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff⟩

omit [FiniteDimensional ℝ E] in
/-- The actual derivative of the transport potential is the constant covector. -/
theorem gaussianPotential_fderiv (x v y : E) :
    fderiv ℝ (gaussianPotential x v) y = innerSL ℝ v := by
  change fderiv ℝ (fun z : E => inner ℝ v (z - x)) y = innerSL ℝ v
  have hd := (innerSL ℝ v).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq,
    innerSL_apply_apply] using hd.fderiv

/-- Its Riemannian gradient is exactly the prescribed source vector. -/
theorem gaussianPotential_gradient (x v y : E) :
    gradFun euclideanMetric (gaussianPotential x v) y = v := by
  change @Eq E _ v
  apply ext_inner_right ℝ
  intro w
  have he := inner_gradFun euclideanMetric (gaussianPotential x v) y w
  rw [mfderiv_eq_fderiv, gaussianPotential_fderiv] at he
  exact he

private theorem euclidean_chartGram (x : E) (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) x i j =
      fun _ => ⟪chartModelBasis E i, chartModelBasis E j⟫_ℝ := by
  funext y
  simp only [chartGramOnE, chartGramMatrix, Matrix.of_apply, chartBasisVecFiber,
    TangentBundle.symmL_model_space]
  rw [euclideanMetric_inner]
  rfl

private theorem euclidean_chartChristoffel (x : E) (i j k : Fin (Module.finrank ℝ E)) :
    chartChristoffel (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) x i j k = 0 := by
  funext y
  rw [chartChristoffel_def]
  simp_rw [euclidean_chartGram]
  simp [partialDeriv]

/-- The Hessian of the affine transport potential vanishes for the actual Euclidean metric. -/
theorem gaussianPotential_hessian_zero (x v y : E) :
    hessFun euclideanMetric (gaussianPotential x v) y = 0 := by
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(ℝ, E)) y)
  intro i
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(ℝ, E)) y)
  intro j
  rw [hessFun_basis_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def]
  have hs : scalarOnE (I := 𝓘(ℝ, E)) y (gaussianPotential x v) = gaussianPotential x v := by
    funext z
    simp only [scalarOnE_def, extChartAt_model_space_eq_id]
    rfl
  rw [hs]
  have hd : partialDeriv (E := E) j (gaussianPotential x v) =
      fun _ => ⟪v, chartModelBasis E j⟫_ℝ := by
    funext z
    rw [partialDeriv, gaussianPotential_fderiv]
    rfl
  rw [hd]
  simp_rw [euclidean_chartChristoffel]
  simp [partialDeriv]
  rfl

/-- The actual geometric Laplacian of the Gaussian transport potential is zero. -/
theorem gaussianPotential_laplacian_zero (x v y : E) :
    ΔG euclideanMetric (gaussianPotentialSmooth x v) y = 0 := by
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (gaussianPotential x v) :=
    (gaussianPotentialSmooth x v).contMDiff
  change ΔG euclideanMetric ⟨gaussianPotential x v, hs⟩ y = 0
  rw [← laplacian_levi_eq euclideanMetric hs y]
  let B := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_hessFun euclideanMetric _ hs
    y B.toBasis (by intro i j; exact B.inner_eq_ite i j)]
  change (∑ i, hessFun euclideanMetric (gaussianPotential x v) y (B i) (B i)) = 0
  rw [gaussianPotential_hessian_zero]
  change (∑ _ : Fin (Module.finrank ℝ E), (0 : ℝ)) = 0
  exact Finset.sum_const_zero

variable [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Direct gradient integration gives the Euclidean transport tensor at every scale. -/
theorem gaussian_gradient_energy (τ : ℝ≥0) (x v w : E) :
    (∫ y, euclideanMetric.inner y
      (gradFun euclideanMetric (gaussianPotential x v) y)
      (gradFun euclideanMetric (gaussianPotential x w) y)
        ∂gaussianHeatMeasure τ x) = ⟪v, w⟫_ℝ := by
  simp only [gaussianPotential_gradient]
  change (∫ _ : E, inner ℝ v w ∂gaussianHeatMeasure τ x) = inner ℝ v w
  simp only [integral_const, probReal_univ, one_smul]

end RicciFlow.HeatTensors
