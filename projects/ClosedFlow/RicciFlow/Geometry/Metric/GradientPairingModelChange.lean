/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.Polarization
import DifferentialGeometry.Geometry.Operator.ModelChange

/-! # The actual mixed gradient Gram entry under identity model change

Only the model vector space changes. The underlying manifold, functions and
evaluation point are identical. Together with the native equality of volume
measures this identifies the actual two-coordinate fiber energy without
transporting the Ricci-flow equation or changing its supplied kernel.
-/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Pointwise differentiability suffices to preserve every mixed Gram
entry of actual scalar gradients on the same underlying manifold. -/
theorem inner_gradientFun_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    (g.transContinuousLinearEquiv e).inner x
      (gradientFun (g.transContinuousLinearEquiv e) f x)
      (gradientFun (g.transContinuousLinearEquiv e) h x) =
        g.inner x (gradientFun g f x) (gradientFun g h x) := by
  let J := I.transContinuousLinearEquiv e
  let Φ := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  have hΦ : MDifferentiableAt J I Φ x := Φ.contMDiff.mdifferentiableAt (by simp)
  have hfJ : MDifferentiableAt J 𝓘(ℝ) f x := by
    change MDifferentiableAt J 𝓘(ℝ) (f ∘ Φ) x
    exact hf.comp x hΦ
  have hhJ : MDifferentiableAt J 𝓘(ℝ) h x := by
    change MDifferentiableAt J 𝓘(ℝ) (h ∘ Φ) x
    exact hh.comp x hΦ
  have hnew := four_mul_inner_gradient_eq_normGradSq_add_sub
    (g.transContinuousLinearEquiv e) hfJ hhJ
  rw [normGradSqFun_transContinuousLinearEquiv g e (fun y => f y + h y) x (hf.add hh),
    normGradSqFun_transContinuousLinearEquiv g e (fun y => f y - h y) x (hf.sub hh)] at hnew
  have hold := four_mul_inner_gradient_eq_normGradSq_add_sub g hf hh
  change 4 * (g.transContinuousLinearEquiv e).inner x
    (gradientFun (g.transContinuousLinearEquiv e) f x)
    (gradientFun (g.transContinuousLinearEquiv e) h x) = _ at hnew
  change 4 * g.inner x (gradientFun g f x) (gradientFun g h x) = _ at hold
  linarith only [hnew, hold]

/-- The full Gram matrix of any finite scalar family is unchanged by the
identity model change, with all original functions and points retained. -/
theorem gradientGramMatrix_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) {k : ℕ}
    (f : Fin k → M → ℝ) (x : M) (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ) (f i) x) :
    Matrix.of (fun i j : Fin k => (g.transContinuousLinearEquiv e).inner x
      (gradientFun (g.transContinuousLinearEquiv e) (f i) x)
      (gradientFun (g.transContinuousLinearEquiv e) (f j) x)) =
      Matrix.of (fun i j : Fin k => g.inner x
        (gradientFun g (f i) x) (gradientFun g (f j) x)) := by
  ext i j
  exact inner_gradientFun_transContinuousLinearEquiv g e (hf i) (hf j)
end RicciFlow.Geometry.Metric
