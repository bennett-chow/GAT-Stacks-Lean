/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior

/-! Metric gradient and original differential exterior products have the same norm. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original differentials and metric gradients give exactly the same exterior norm. -/
theorem norm_exterior_gradient_eq_norm_exterior_mfderiv
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) x)‖ =
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  have hd := norm_exterior_mfderiv_sq_eq_det_gram g u x
  have hg := exteriorPower.inner_ιMulti_self (fun a => gradFun g (u a) x)
  rw [real_inner_self_eq_norm_sq] at hg
  have hs : ‖exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) x)‖ ^ 2 =
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖ ^ 2 := hg.trans hd.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
end DifferentialGeometry
