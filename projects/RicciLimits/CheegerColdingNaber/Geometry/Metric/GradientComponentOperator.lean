/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientExterior
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Component gradients inherit the actual Euclidean-map differential operator norm. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- With the domain norm supplied by the actual Riemannian metric and the
canonical Euclidean norm on the target, every component gradient is bounded
by the operator norm of the original map differential. -/
theorem sqrt_inner_grad_component_le_norm_mfderiv
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : M → EuclideanSpace ℝ (Fin k)) {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x) (a : Fin k) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    Real.sqrt (g.inner x (gradFun g (fun y => u y a) x) (gradFun g (fun y => u y a) x)) ≤
      ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x)‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj a
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
    simpa only [p, EuclideanSpace.coe_proj, one_mul] using! (PiLp.norm_apply_le v a))
  have hpM : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ) ∞ p :=
    p.contDiff.contMDiff
  have hm := mfderiv_comp x (hpM.mdifferentiable (by simp) (u x)) hu
  rw [mfderiv_eq_fderiv, p.fderiv] at hm
  have he : mfderiv I 𝓘(ℝ, ℝ) (fun y => u y a) x =
      p.comp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x) := hm
  rw [← norm_mfderiv_eq_sqrt_inner_gradFun g (fun y => u y a) x, he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (one_mul _))
end DifferentialGeometry
