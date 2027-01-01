/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientComponentOperator
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! Sharp joint bounds for actual gradient components of a Euclidean-valued map. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The squared mixed-gradient components sum to the squared norm of the
actual map differential applied to the test gradient, and hence satisfy the
operator bound without a coordinate-count factor. -/
theorem sum_sq_inner_grad_components_le_norm_mfderiv_sq_mul
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : M → EuclideanSpace ℝ (Fin k)) (v : M → ℝ) {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∑ α, (g.inner x (gradFun g (fun y => u y α) x) (gradFun g v x)) ^ 2 ≤
      ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x)‖ ^ 2 * normGradSqFun g v x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let D : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x
  have hcomp (α : Fin k) :
      g.inner x (gradFun g (fun y => u y α) x) (gradFun g v x) =
        (D (gradFun g v x)) α := by
    let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj α
    have hpM : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ) ∞ p :=
      p.contDiff.contMDiff
    have hm := mfderiv_comp x (hpM.mdifferentiable (by simp) (u x)) hu
    rw [mfderiv_eq_fderiv, p.fderiv] at hm
    rw [inner_gradFun]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (gradFun g v x)) hm
  have hn : ‖gradFun g v x‖ ^ 2 = normGradSqFun g v x := by
    change ‖gradFun g v x‖ ^ 2 = inner ℝ (gradFun g v x) (gradFun g v x)
    exact (real_inner_self_eq_norm_sq _).symm
  simp only [hcomp, ← EuclideanSpace.real_norm_sq_eq]
  have hh := pow_le_pow_left₀ (norm_nonneg (D (gradFun g v x)))
    (D.le_opNorm (gradFun g v x)) 2
  simpa only [mul_pow, hn, D] using hh
end DifferentialGeometry
