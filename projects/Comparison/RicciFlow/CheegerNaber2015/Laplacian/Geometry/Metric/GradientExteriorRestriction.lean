/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalWeightedHessian

/-! Original differential-wedge norms under canonical restriction to their open domain. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Canonical restriction preserves the actual metric norm of the original
exterior differentials, including rank-deficient and zero wedges. -/
theorem norm_exterior_mfderiv_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) (x : U) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (TangentSpace I : U → Type _) :=
      ⟨(g.restrictOpen U).toRiemannianMetric⟩
    (letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
     letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
     ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
       fun a => mfderiv I 𝓘(ℝ, ℝ) (fun y : U => u a (y : M)) x)‖) =
    (letI : NormedSpace ℝ (TangentSpace I (x : M)) := inferInstance
     letI : InnerProductSpace ℝ (TangentSpace I (x : M) →L[ℝ] ℝ) := inferInstance
     ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I (x : M) →L[ℝ] ℝ from
       fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) (x : M))‖) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : U → Type _) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  have hg (a : Fin k) := gradFun_restrictOpen g U (u a) x
    (((hu a).contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
  simp only [mfderiv_subtype_val_apply] at hg
  have hG : (Matrix.of fun a b : Fin k => (g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (fun y : U => u a (y : M)) x)
      (gradFun (g.restrictOpen U) (fun y : U => u b (y : M)) x)) =
      Matrix.of (fun a b : Fin k => g.inner (x : M)
        (gradFun g (u a) (x : M)) (gradFun g (u b) (x : M))) := by
    ext a b
    simp only [Matrix.of_apply]
    change g.inner (x : M) _ _ = _
    rw [hg a, hg b]
  have h1 := norm_exterior_mfderiv_sq_eq_det_gram (g.restrictOpen U)
    (fun a (y : U) => u a (y : M)) x
  have h2 := norm_exterior_mfderiv_sq_eq_det_gram g u (x : M)
  rw [hG] at h1
  dsimp only at h1 h2 ⊢
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (TangentSpace I (x : M)) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I (x : M) →L[ℝ] ℝ) := inferInstance
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)
end DifferentialGeometry
