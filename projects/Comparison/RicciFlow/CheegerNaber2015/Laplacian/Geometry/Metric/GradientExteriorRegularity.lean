/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Smooth squared norms of the original differential wedges, including rank loss. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The squared metric norm of the actual differential wedge is smooth wherever
the original functions are smooth, without a rank assumption. -/
theorem contMDiffOn_norm_exterior_mfderiv_sq
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖ ^ 2) U := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hg (a b : Fin k) := contMDiffOn_inner_gradFun g hU (hu a) (hu b)
  have hd : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => Matrix.det (Matrix.of fun a b : Fin k =>
        g.inner x (gradFun g (u a) x) (gradFun g (u b) x))) U := by
    have heq : (fun x => Matrix.det (Matrix.of fun a b : Fin k =>
        g.inner x (gradFun g (u a) x) (gradFun g (u b) x))) =
        fun x => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) *
          ∏ a, g.inner x (gradFun g (u (σ a)) x) (gradFun g (u a) x) := by
      funext x
      rw [Matrix.det_apply]
      simp [Units.smul_def]
    rw [heq]
    intro x hx
    exact ContMDiffWithinAt.sum fun σ _ =>
      contMDiffWithinAt_const.mul (ContMDiffWithinAt.prod fun a _ => hg (σ a) a x hx)
  convert hd using 1
  funext x
  exact norm_exterior_mfderiv_sq_eq_det_gram g u x
end DifferentialGeometry
