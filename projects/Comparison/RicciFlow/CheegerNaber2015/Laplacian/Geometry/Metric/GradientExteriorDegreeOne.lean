/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramEnergy

/-! The canonical degree-one exterior norm is the actual scalar gradient length. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Degree-one exterior norms agree with the scalar gradient length,
including at critical points. -/
theorem norm_exterior_mfderiv_degree_one_eq_gradient_length
    (g : SmoothRiemannianMetric I M) (u : Fin 1 → M → ℝ) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ 1 (show Fin 1 → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖ = Real.sqrt (normGradSqFun g (u 0) x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  have hh := norm_exterior_mfderiv_sq_eq_det_gram g u x
  rw [Matrix.det_fin_one] at hh
  have hs := Real.sq_sqrt (normGradSqFun_nonneg g (u 0) x)
  dsimp only at hh ⊢
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  exact hh.trans hs.symm
end DifferentialGeometry
