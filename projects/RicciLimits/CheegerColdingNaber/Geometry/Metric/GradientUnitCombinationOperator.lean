/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.FunctionalAnalysis.OperatorNormUnitDual
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import CheegerColdingNaber.Geometry.Metric.GradientComponentOperator

/-! Unit scalar-gradient bounds give the actual Euclidean-map differential norm. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The natural Riemannian-to-Euclidean differential operator norm is bounded
by a common gradient-length bound for every unit scalar combination. -/
theorem norm_mfderiv_le_of_unit_gradient_combinations
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : M → EuclideanSpace ℝ (Fin k)) {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ c : Fin k → ℝ, (∑ i, c i ^ 2) = 1 →
      Real.sqrt (normGradSqFun g (fun y => ∑ i, c i * u y i) x) ≤ C) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x)‖ ≤ C := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_inner_compositions _ hC
  intro c hc
  let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := innerSL ℝ c
  have hpM : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ) ∞ p :=
    p.contDiff.contMDiff
  have hm := mfderiv_comp x (hpM.mdifferentiable (by simp) (u x)) hu
  rw [mfderiv_eq_fderiv, p.fderiv] at hm
  have he : p ∘ u = fun y => ∑ i, c i * u y i := by
    funext y
    change inner ℝ c (u y) = _
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hc' : ∑ i, c i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hc, one_pow]
  have hm' : mfderiv I 𝓘(ℝ, ℝ) (p ∘ u) x =
      p.comp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) u x) := hm
  rw [he] at hm'
  have hbound := h c hc'
  rw [normGradSqFun_def, ← norm_mfderiv_eq_sqrt_inner_gradFun g, hm'] at hbound
  exact hbound
end DifferentialGeometry
