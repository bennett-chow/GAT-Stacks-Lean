/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientComponentOperator

/-! Actual gradient chain rules for arbitrary smooth weights of a Euclidean coordinate map. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual gradient of a full Euclidean-coordinate composition is the
linear combination of the coordinate gradients with the ordinary partial derivatives. -/
theorem gradFun_comp_euclidean_eq_sum
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (q : M → EuclideanSpace ℝ (Fin k)) {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) q x)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : DifferentiableAt ℝ ψ (q x)) :
    gradFun g (ψ ∘ q) x = ∑ α,
      fderiv ℝ ψ (q x) (EuclideanSpace.single α 1) • gradFun g (fun y => q y α) x := by
  classical
  apply metricFlatLinear_injective g x
  simp only [map_sum, map_smul]
  ext w
  change g.inner x (gradFun g (ψ ∘ q) x) w =
    (∑ α, fderiv ℝ ψ (q x) (EuclideanSpace.single α 1) •
      metricFlatLinear g x (gradFun g (fun y => q y α) x)) w
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [inner_gradFun]
  have hm := mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hψ) hq
  rw [mfderiv_eq_fderiv] at hm
  rw [hm]
  let D : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) q x
  have hsum (z : EuclideanSpace ℝ (Fin k)) :
      (∑ α, z α • EuclideanSpace.single α 1) = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr z
  change fderiv ℝ ψ (q x) (D w) = _
  rw [← hsum (D w), map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_smul, smul_eq_mul]
  have hc : (D w) α = g.inner x (gradFun g (fun y => q y α) x) w := by
    let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj α
    have hpM : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ) ∞ p :=
      p.contDiff.contMDiff
    have hcomp := mfderiv_comp x (hpM.mdifferentiable (by simp) (q x)) hq
    rw [mfderiv_eq_fderiv, p.fderiv] at hcomp
    rw [inner_gradFun]
    exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L w) hcomp).symm
  rw [hc]
  change _ = _ * g.inner x (gradFun g (fun y => q y α) x) w
  ring
end DifferentialGeometry
