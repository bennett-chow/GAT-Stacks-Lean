/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianProduct

/-! # Actual spatial gradients of finite Gaussian sums -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix

/-- Derivative in the phase variable, with normalization and gap fixed. -/
theorem hasDerivAt_gaussianPhase_phase (d h z : ℝ) :
    HasDerivAt (gaussianPhase d h) (-gaussianPhase d h z / (4 * h)) z := by
  have hD := (((hasDerivAt_id z).neg.div_const (4 * h)).exp).const_mul
    ((4 * Real.pi * h) ^ (-d / 2))
  convert! hD using 1
  simp only [gaussianPhase, Pi.neg_apply, id_eq]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual metric gradient of the Gaussian phase has its precise reciprocal
gap factor. -/
theorem gradientFun_gaussianPhase (g : SmoothRiemannianMetric I M)
    (d h : ℝ) {S : M → ℝ} {x : M} (hS : MDifferentiableAt I 𝓘(ℝ, ℝ) S x) :
    gradientFun g (fun y => gaussianPhase d h (S y)) x =
      (-gaussianPhase d h (S x) / (4 * h)) • gradientFun g S x := by
  rw [gradientFun_comp g (hasDerivAt_gaussianPhase_phase d h (S x)).differentiableAt hS,
    (hasDerivAt_gaussianPhase_phase d h (S x)).deriv]

/-- Pairing the gradient of a finite Gaussian sum against any tangent vector
gives the differentiated amplitudes and the exact phase contribution. -/
theorem inner_gradientFun_gaussianPhase_sum
    (g : SmoothRiemannianMetric I M) (d h : ℝ) (N : ℕ)
    {S : M → ℝ} {ψ : ℕ → M → ℝ} {x : M}
    (hS : MDifferentiableAt I 𝓘(ℝ, ℝ) S x)
    (hψ : ∀ j ≤ N, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ j) x)
    (v : TangentSpace I x) :
    g.inner x v (gradientFun g
      (fun y => gaussianPhase d h (S y) * ∑ j ∈ Finset.range (N + 1), h ^ j * ψ j y) x) =
      gaussianPhase d h (S x) *
        ∑ j ∈ Finset.range (N + 1), h ^ j * g.inner x v (gradientFun g (ψ j) x) -
      gaussianPhase d h (S x) / (4 * h) *
        (∑ j ∈ Finset.range (N + 1), h ^ j * ψ j x) * g.inner x v (gradientFun g S x) := by
  let F : M → ℝ := fun y => ∑ j ∈ Finset.range (N + 1), h ^ j * ψ j y
  have hfun : F = ∑ j ∈ Finset.range (N + 1), h ^ j • ψ j := by
    funext y
    simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x := by
    rw [hfun]
    apply mdifferentiableAt_finset_sum
    intro j hj
    exact mdifferentiableAt_const.mul (hψ j (by simpa using hj))
  have hG : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => gaussianPhase d h (S y)) x :=
    (hasDerivAt_gaussianPhase_phase d h (S x)).differentiableAt.mdifferentiableAt.comp x hS
  have hgradF : gradientFun g F x = ∑ j ∈ Finset.range (N + 1),
      h ^ j • gradientFun g (ψ j) x := by
    rw [hfun, gradientFun_sum_smul g _ _ (fun j hj => hψ j (by simpa using hj))]
  rw [show (fun y => gaussianPhase d h (S y) * ∑ j ∈ Finset.range (N + 1), h ^ j * ψ j y) =
      (fun y => gaussianPhase d h (S y) * F y) from rfl,
    gradientFun_mul g hG hF, hgradF, gradientFun_gaussianPhase g d h hS]
  simp only [map_add, map_smul, smul_eq_mul, map_sum, F]
  ring

end HeatParametrix
