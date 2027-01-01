/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingCoordinatesScaling
import RicciFlow.Geometry.Operator.Gradient.PairingScaling
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoJacobianRegularity
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OneJacobianHeat

/-! # Exact parabolic invariance of the two actual original prefix Jacobians

Coordinates and metric rescale together. Critical points are retained and
no Ricci-flow or kernel equation is needed for these pointwise identities.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Under canonical length/time scaling, both actual zero-regularization
prefix Jacobians agree at the corresponding original physical point. -/
theorem unregularized_prefix_jacobians_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ)
    {c : ℝ} (hc : 0 < c) (t₀ t : ℝ) (x : M)
    (hy : ∀ i, MDifferentiableAt I 𝓘(ℝ) (y i t) x) :
    regularizedGradientLength (rescaledMetricFamily g c hc t₀)
      (rescaledSplittingCoordinates c t₀ y 0) 0 (c * (t - t₀)) x =
      regularizedGradientLength g (y 0) 0 t x ∧
    regularizedOrderedTwoJacobian (rescaledMetricFamily g c hc t₀)
      (rescaledSplittingCoordinates c t₀ y) 0 (c * (t - t₀)) x =
      regularizedOrderedTwoJacobian g y 0 t x := by
  let G := rescaledMetricFamily g c hc t₀
  let z := rescaledSplittingCoordinates c t₀ y
  let τ := c * (t - t₀)
  have htime : t₀ + τ / c = t := by
    dsimp only [τ]
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hmetric : G τ = scaleMetric c hc (g t) := by
    dsimp only [G, rescaledMetricFamily]
    rw [htime]
  have hz (i : Fin 2) : z i τ = fun w => Real.sqrt c * y i t w := by
    funext w
    dsimp only [z, rescaledSplittingCoordinates]
    rw [htime]
  have hgrad (i : Fin 2) : gradientFun (g t) (z i τ) x =
      Real.sqrt c • gradientFun (g t) (y i t) x := by
    rw [hz]
    exact gradientFun_const_smul _ _ (hy i)
  have hpair (i j : Fin 2) : (G τ).inner x
      (gradientFun (G τ) (z i τ) x) (gradientFun (G τ) (z j τ) x) =
      (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) := by
    rw [hmetric, gradient_pairing_scaleMetric, hgrad i, hgrad j]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc (Real.sqrt c), ← pow_two, Real.sq_sqrt hc.le,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  constructor
  · change Real.sqrt (normGradSqFun (G τ) (z 0 τ) x + 0 ^ 2) =
      Real.sqrt (normGradSqFun (g t) (y 0 t) x + 0 ^ 2)
    congr 2
    exact hpair 0 0
  · change Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (G τ) x 2
        (orderedDifferentialTensor z τ x) / 2 + 0 ^ 2) =
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 2
        (orderedDifferentialTensor y t x) / 2 + 0 ^ 2)
    rw [normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram,
      normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram, hpair 0 0,
      hpair 1 1, hpair 0 1]
end RicciFlow.Geometry.Operator
