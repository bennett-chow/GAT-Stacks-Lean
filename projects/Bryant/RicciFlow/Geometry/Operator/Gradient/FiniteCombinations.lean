/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Gradient pairings of finite scalar combinations -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual gradient pairing is bilinear in finite scalar combinations.
Only differentiability at the point where the pairing is evaluated is used. -/
theorem gradient_pairing_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : SmoothRiemannianMetric I M) {f : ι → M → ℝ} {h : κ → M → ℝ} {x : M}
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ) (f i) x)
    (hh : ∀ j, MDifferentiableAt I 𝓘(ℝ) (h j) x) (a : ι → ℝ) (b : κ → ℝ) :
    g.inner x (gradientFun g (∑ i, a i • f i) x) (gradientFun g (∑ j, b j • h j) x) =
      ∑ i, ∑ j, a i * b j * g.inner x (gradientFun g (f i) x) (gradientFun g (h j) x) := by
  classical
  rw [gradientFun_sum_smul g Finset.univ a (fun i _ => hf i),
    gradientFun_sum_smul g Finset.univ b (fun j _ => hh j)]
  calc
    _ = ∑ i, a i * g.inner x (∑ j, b j • gradientFun g (h j) x)
        (gradientFun g (f i) x) := by
      rw [g.symm]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [g.symm]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

end DifferentialGeometry.Geometry.Operator
